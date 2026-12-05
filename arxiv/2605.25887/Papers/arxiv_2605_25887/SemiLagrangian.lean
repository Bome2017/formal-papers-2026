module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: León Ávila, Manuel Castro, Victor
   Michel-Dansac, José M. Gallardo, "Well-Balanced Schemes for Hyperbolic Kinetic Relaxation",
   arXiv:2605.25887, https://arxiv.org/abs/2605.25887. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.SemiLagrangian.GridNorm
public import PaperLib.NumericalAnalysis.TimeIntegration.AdaptiveSplitting
public import Papers.arxiv_2605_25887.KineticSplitting
public import Papers.arxiv_2605_25887.WellBalancedReconstruction

/-!
# Semi-Lagrangian Well-Balanced Kinetic Relaxation Schemes

Dual-mesh globally continuous reconstructions, semi-Lagrangian characteristic fluctuation transport,
and exact well-balancedness of first-order, Strang-split, and multi-node quadrature semi-Lagrangian
kinetic relaxation schemes from Section 3.2 of Ávila León, Castro Díaz, Gallardo, and Michel-Dansac
(`arXiv:2605.25887v2`) under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2605.25887».dualCellIndex`, `Papers.«arxiv-2605.25887».dualWeight`,
  `Papers.«arxiv-2605.25887».dualWeight_dualCellIndex_eq_gridLocalCoord`,
  `Papers.«arxiv-2605.25887».globalContinuousReconstruct`,
  `Papers.«arxiv-2605.25887».continuous_globalContinuousReconstruct`
- `Papers.«arxiv-2605.25887».semiLagrangianTransportPos`,
  `Papers.«arxiv-2605.25887».semiLagrangianTransportNeg`,
  `Papers.«arxiv-2605.25887».IsSemiLagrangianStep`,
  `Papers.«arxiv-2605.25887».isSemiLagrangianStep_equilibrium`,
  `Papers.«arxiv-2605.25887».semiLagrangianScheme`,
  `Papers.«arxiv-2605.25887».semiLagrangianScheme_wellBalanced`,
  `Papers.«arxiv-2605.25887».semiLagrangianScheme_wellBalanced_of_lipschitzOn`
- `Papers.«arxiv-2605.25887».quadSemiLagrangianTransportNeg`,
  `Papers.«arxiv-2605.25887».quadSemiLagrangianTransportPos`,
  `Papers.«arxiv-2605.25887».quadSemiLagrangianScheme`,
  `Papers.«arxiv-2605.25887».quadSemiLagrangianScheme_wellBalanced`

## Source correspondence

- `arXiv:2605.25887v2`, Section 3.2, eqs. (3.14)–(3.17) and Theorem 3.3.
-/

public section

open scoped Topology

namespace Papers.arxiv_2605_25887

open Quadrature

local notation "State" m => EuclideanSpace ℝ (Fin m)

/-! ### Semi-Lagrangian Dual-Mesh Globally Continuous Reconstruction -/

section DualMeshReconstruction

/-- Dual-mesh cell index `gridCellIndex Δx (x - x₀)` locating `x` inside `[x_j, x_{j+1})`. -/
noncomputable def dualCellIndex (x₀ dx x : ℝ) : ℤ := NumericalAnalysis.gridCellIndex dx (x - x₀)

lemma dualCellIndex_def (x₀ dx x : ℝ) :
    dualCellIndex x₀ dx x = NumericalAnalysis.gridCellIndex dx (x - x₀) := by rfl

/-- Explicit floor formula `dualCellIndex x₀ dx x = ⌊(x - x₀) / dx⌋`. -/
theorem dualCellIndex_eq_floor (x₀ dx x : ℝ) : dualCellIndex x₀ dx x = ⌊(x - x₀) / dx⌋ :=
  NumericalAnalysis.gridCellIndex_apply dx (x - x₀)

/-- For `0 < Δx`, every `x ∈ ℝ` belongs to `[x_{dualCellIndex x}, x_{dualCellIndex x + 1})`. -/
theorem mem_Ico_dualCellIndex (x₀ : ℝ) {dx : ℝ} (hdx : 0 < dx) (x : ℝ) :
    x ∈ Set.Ico (cellMid x₀ dx (dualCellIndex x₀ dx x))
      (cellMid x₀ dx (dualCellIndex x₀ dx x + 1)) := by
  rw [Set.mem_Ico, cellMid_eq, cellMid_eq, dualCellIndex_eq_floor, Int.cast_add, Int.cast_one]
  exact ⟨by linarith [(le_div_iff₀ hdx).mp (Int.floor_le ((x - x₀) / dx))],
    by linarith [(div_lt_iff₀ hdx).mp (Int.lt_floor_add_one ((x - x₀) / dx))]⟩

/-- For `Δx ≠ 0`, `dualCellIndex` evaluates at the cell center `x_j` to `j`. -/
theorem dualCellIndex_cellMid (x₀ : ℝ) {dx : ℝ} (hdx : dx ≠ 0) (j : ℤ) :
    dualCellIndex x₀ dx (cellMid x₀ dx j) = j := by
  rw [dualCellIndex_eq_floor, cellMid_eq, add_sub_cancel_left, mul_div_cancel_right₀ _ hdx,
    Int.floor_intCast]

/-- If `0 < Δx` and `x ∈ [x_j, x_{j+1})`, then `dualCellIndex x₀ dx x = j`. -/
theorem dualCellIndex_eq_of_mem_Ico {x₀ dx : ℝ} (hdx : 0 < dx) {j : ℤ} {x : ℝ}
    (hx : x ∈ Set.Ico (cellMid x₀ dx j) (cellMid x₀ dx (j + 1))) : dualCellIndex x₀ dx x = j := by
  rcases hx with ⟨hlo, hhi⟩
  rw [cellMid_eq] at hlo; rw [cellMid_eq, Int.cast_add, Int.cast_one] at hhi
  rw [dualCellIndex_eq_floor, Int.floor_eq_iff]
  exact ⟨(le_div_iff₀ hdx).mpr (by linarith), (div_lt_iff₀ hdx).mpr (by linarith)⟩

/-- Dual-mesh linear interpolation weight `α_j(x) = (x - x_j) / Δx`. -/
noncomputable def dualWeight (x₀ dx : ℝ) (j : ℤ) (x : ℝ) : ℝ := (x - cellMid x₀ dx j) / dx

lemma dualWeight_def (x₀ dx : ℝ) (j : ℤ) (x : ℝ) :
    dualWeight x₀ dx j x = (x - cellMid x₀ dx j) / dx := by rfl

/-- At the left dual node `x_j`, the linear interpolation weight `dualWeight` vanishes. -/
@[simp] theorem dualWeight_cellMid_self (x₀ dx : ℝ) (j : ℤ) :
    dualWeight x₀ dx j (cellMid x₀ dx j) = 0 := by rw [dualWeight_def, sub_self, zero_div]

/-- At the right dual node `x_{j+1}` (`Δx ≠ 0`), the linear interpolation weight equals `1`. -/
theorem dualWeight_cellMid_add_one (x₀ : ℝ) {dx : ℝ} (hdx : dx ≠ 0) (j : ℤ) :
    dualWeight x₀ dx j (cellMid x₀ dx (j + 1)) = 1 := by
  rw [dualWeight_def, cellMid_add_one_sub_cellMid, div_self hdx]

/-- On `[x_j, x_{j+1}]` with `0 < Δx`, `dualWeight x₀ dx j x ∈ [0, 1]`. -/
theorem dualWeight_mem_Icc_of_mem_Icc {x₀ dx : ℝ} (hdx : 0 < dx) {j : ℤ} {x : ℝ}
    (hx : x ∈ Set.Icc (cellMid x₀ dx j) (cellMid x₀ dx (j + 1))) :
    dualWeight x₀ dx j x ∈ Set.Icc (0 : ℝ) 1 := by
  rcases hx with ⟨hlo, hhi⟩; rw [Set.mem_Icc, dualWeight_def]
  exact ⟨div_nonneg (sub_nonneg.mpr hlo) hdx.le,
    (div_le_one hdx).mpr (by linarith [cellMid_add_one_sub_cellMid x₀ dx j])⟩

/-- Bridge from `dualWeight` at `dualCellIndex x₀ dx x` to `NumericalAnalysis.gridLocalCoord`. -/
theorem dualWeight_dualCellIndex_eq_gridLocalCoord {x₀ dx : ℝ} (hdx : dx ≠ 0) (x : ℝ) :
    dualWeight x₀ dx (dualCellIndex x₀ dx x) x = NumericalAnalysis.gridLocalCoord dx (x - x₀) := by
  rw [dualWeight_def, cellMid_eq, dualCellIndex_def, NumericalAnalysis.gridLocalCoord_apply,
    show x - (x₀ + (NumericalAnalysis.gridCellIndex dx (x - x₀) : ℝ) * dx) =
      (x - x₀) - (NumericalAnalysis.gridCellIndex dx (x - x₀) : ℝ) * dx by ring,
    sub_div, mul_div_cancel_right₀ _ hdx]

/-- Globally continuous dual-mesh physical reconstruction blending `P_j` and `P_{j+1}` on
`[x_j, x_{j+1}]`. -/
noncomputable def globalContinuousReconstruct {E : Type*} [AddCommGroup E] [Module ℝ E]
    (x₀ dx : ℝ) (P : ℤ → (ℤ → E) → ℝ → E) (uBar : ℤ → E) (x : ℝ) : E :=
  (1 - dualWeight x₀ dx (dualCellIndex x₀ dx x) x) • P (dualCellIndex x₀ dx x) uBar x +
    dualWeight x₀ dx (dualCellIndex x₀ dx x) x • P (dualCellIndex x₀ dx x + 1) uBar x

lemma globalContinuousReconstruct_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (x₀ dx : ℝ) (P : ℤ → (ℤ → E) → ℝ → E) (uBar : ℤ → E) (x : ℝ) :
    globalContinuousReconstruct x₀ dx P uBar x =
      (1 - dualWeight x₀ dx (dualCellIndex x₀ dx x) x) • P (dualCellIndex x₀ dx x) uBar x +
        dualWeight x₀ dx (dualCellIndex x₀ dx x) x •
          P (dualCellIndex x₀ dx x + 1) uBar x := by rfl

/-- Closed-interval evaluation formula `(1 - α_j(x)) P_j(x) + α_j(x) P_{j+1}(x)` on
`[x_j, x_{j+1}]`. -/
theorem globalContinuousReconstruct_eq_of_mem_Icc {E : Type*} [AddCommGroup E] [Module ℝ E]
    {x₀ dx : ℝ} (hdx : 0 < dx) (P : ℤ → (ℤ → E) → ℝ → E) (uBar : ℤ → E) {j : ℤ} {x : ℝ}
    (hx : x ∈ Set.Icc (cellMid x₀ dx j) (cellMid x₀ dx (j + 1))) :
    globalContinuousReconstruct x₀ dx P uBar x =
      (1 - dualWeight x₀ dx j x) • P j uBar x + dualWeight x₀ dx j x • P (j + 1) uBar x := by
  rcases lt_or_eq_of_le hx.2 with hlt | rfl
  · rw [globalContinuousReconstruct_def, dualCellIndex_eq_of_mem_Ico hdx ⟨hx.1, hlt⟩]
  · rw [globalContinuousReconstruct_def, dualCellIndex_cellMid x₀ hdx.ne' (j + 1),
      dualWeight_cellMid_self, dualWeight_cellMid_add_one x₀ hdx.ne' j]; simp

/-- Global topological continuity of `globalContinuousReconstruct` on `ℝ` whenever `0 < Δx` and
each local reconstruction `P_j(·; uBar)` is continuous on `ℝ`. -/
theorem continuous_globalContinuousReconstruct {E : Type*} [TopologicalSpace E]
    [AddCommGroup E] [Module ℝ E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    {x₀ dx : ℝ} (hdx : 0 < dx) {P : ℤ → (ℤ → E) → ℝ → E} {uBar : ℤ → E}
    (hP : ∀ j : ℤ, Continuous (P j uBar)) :
    Continuous (globalContinuousReconstruct x₀ dx P uBar) := by
  rw [continuous_iff_continuousAt]; intro x
  let g : ℤ → ℝ → E := fun k y ↦
    (1 - dualWeight x₀ dx k y) • P k uBar y + dualWeight x₀ dx k y • P (k + 1) uBar y
  have hcw : ∀ k : ℤ, Continuous (dualWeight x₀ dx k) := fun k ↦
    (continuous_id.sub continuous_const).div_const dx
  have hg : ∀ k : ℤ, Continuous (g k) := fun k ↦
    ((continuous_const.sub (hcw k)).smul (hP k)).add ((hcw k).smul (hP (k + 1)))
  set j := dualCellIndex x₀ dx x; have hx := mem_Ico_dualCellIndex x₀ hdx x
  rcases lt_or_eq_of_le hx.1 with hlt | heq
  · refine (hg j).continuousAt.congr ?_
    filter_upwards [Ioo_mem_nhds hlt hx.2] with y hy
    exact (globalContinuousReconstruct_eq_of_mem_Icc hdx P uBar (Set.Ioo_subset_Icc_self hy)).symm
  · rw [← heq, ContinuousAt, show 𝓝 (cellMid x₀ dx j) =
        𝓝[≤] (cellMid x₀ dx j) ⊔ 𝓝[≥] (cellMid x₀ dx j) by
      rw [← nhdsWithin_univ, ← Set.Iic_union_Ici, nhdsWithin_union], Filter.tendsto_sup]
    have hltL : cellMid x₀ dx (j - 1) < cellMid x₀ dx j := by
      have hd := cellMid_add_one_sub_cellMid x₀ dx (j - 1); rw [sub_add_cancel] at hd; linarith
    have hltR : cellMid x₀ dx j < cellMid x₀ dx (j + 1) := by
      linarith [cellMid_add_one_sub_cellMid x₀ dx j]
    constructor
    · rw [show globalContinuousReconstruct x₀ dx P uBar (cellMid x₀ dx j) =
          g (j - 1) (cellMid x₀ dx j) from
        globalContinuousReconstruct_eq_of_mem_Icc (x₀ := x₀) hdx P uBar (j := j - 1)
          (x := cellMid x₀ dx j) ⟨hltL.le, by rw [sub_add_cancel]⟩]
      refine (((hg (j - 1)).continuousAt).mono_left nhdsWithin_le_nhds).congr' ?_
      filter_upwards [Icc_mem_nhdsLE hltL] with y hy
      exact (globalContinuousReconstruct_eq_of_mem_Icc (x₀ := x₀) hdx P uBar
        (j := j - 1) (by rwa [sub_add_cancel])).symm
    · rw [globalContinuousReconstruct_eq_of_mem_Icc hdx P uBar ⟨le_rfl, hltR.le⟩]
      refine (((hg j).continuousAt).mono_left nhdsWithin_le_nhds).congr' ?_
      filter_upwards [Icc_mem_nhdsGE hltR] with y hy
      exact (globalContinuousReconstruct_eq_of_mem_Icc hdx P uBar hy).symm

end DualMeshReconstruction

/-! ### Semi-Lagrangian Characteristic Fluctuation Transport and Exact Well-Balancedness -/

section SemiLagrangian
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Positive-velocity characteristic kinetic evaluation `m_+(P^n(x - λ(t - t^n)))`. -/
noncomputable def slKineticCharPos (flux : E → E) (lam : ℝ) (PGlobal : ℝ → E) (t₀ x t : ℝ) : E :=
  kineticEqPos flux lam (PGlobal (x - lam * (t - t₀)))

/-- Negative-velocity characteristic kinetic evaluation `m_-(P^n(x + λ(t - t^n)))`. -/
noncomputable def slKineticCharNeg (flux : E → E) (lam : ℝ) (PGlobal : ℝ → E) (t₀ x t : ℝ) : E :=
  kineticEqNeg flux lam (PGlobal (x + lam * (t - t₀)))

/-- Positive-velocity local stationary characteristic projection
`m_+(u_i^{e,n}(x - λ(t - t^n)))`. -/
noncomputable def slSteadyCharPos (flux : E → E) (lam : ℝ) (uLoc : ℤ → ℝ → E)
    (t₀ : ℝ) (i : ℤ) (x t : ℝ) : E := kineticEqPos flux lam (uLoc i (x - lam * (t - t₀)))

/-- Negative-velocity local stationary characteristic projection
`m_-(u_i^{e,n}(x + λ(t - t^n)))`. -/
noncomputable def slSteadyCharNeg (flux : E → E) (lam : ℝ) (uLoc : ℤ → ℝ → E)
    (t₀ : ℝ) (i : ℤ) (x t : ℝ) : E := kineticEqNeg flux lam (uLoc i (x + lam * (t - t₀)))

/-- Characteristic transport invariance `δf_±(x, t) = δf_±(x ∓ λ(t - t₀), t₀)`. -/
theorem slFluctuation_char_invariance (flux : E → E) (lam : ℝ) (PGlobal : ℝ → E)
    (uLoc : ℤ → ℝ → E) (t₀ : ℝ) (i : ℤ) (x t : ℝ) :
    slKineticCharPos flux lam PGlobal t₀ x t - slSteadyCharPos flux lam uLoc t₀ i x t =
      slKineticCharPos flux lam PGlobal t₀ (x - lam * (t - t₀)) t₀ -
        slSteadyCharPos flux lam uLoc t₀ i (x - lam * (t - t₀)) t₀ ∧
    slKineticCharNeg flux lam PGlobal t₀ x t - slSteadyCharNeg flux lam uLoc t₀ i x t =
      slKineticCharNeg flux lam PGlobal t₀ (x + lam * (t - t₀)) t₀ -
        slSteadyCharNeg flux lam uLoc t₀ i (x + lam * (t - t₀)) t₀ := by
  simp [slKineticCharPos, slSteadyCharPos, slKineticCharNeg, slSteadyCharNeg]

/-- Semi-Lagrangian positive-velocity fluctuation transport update at cell center `x_i`. -/
noncomputable def semiLagrangianTransportPos (x₀ dx : ℝ) (flux : E → E) (lam dt : ℝ)
    (PGlobal : ℝ → E) (uLoc : ℤ → ℝ → E) (i : ℤ) : E :=
  kineticEqPos flux lam (PGlobal (cellMid x₀ dx i - lam * dt)) -
    kineticEqPos flux lam (uLoc i (cellMid x₀ dx i - lam * dt)) +
    kineticEqPos flux lam (uLoc i (cellMid x₀ dx i))

/-- Semi-Lagrangian negative-velocity fluctuation transport update at cell center `x_i`. -/
noncomputable def semiLagrangianTransportNeg (x₀ dx : ℝ) (flux : E → E) (lam dt : ℝ)
    (PGlobal : ℝ → E) (uLoc : ℤ → ℝ → E) (i : ℤ) : E :=
  kineticEqNeg flux lam (PGlobal (cellMid x₀ dx i + lam * dt)) -
    kineticEqNeg flux lam (uLoc i (cellMid x₀ dx i + lam * dt)) +
    kineticEqNeg flux lam (uLoc i (cellMid x₀ dx i))

/-- `semiLagrangianTransport±` evaluate `δf_±(x_i, t₀ + Δt) + f_{±,i}^{e,n}(x_i, t₀)`. -/
theorem semiLagrangianTransport_eq_char (x₀ dx : ℝ) (flux : E → E) (lam dt : ℝ)
    (PGlobal : ℝ → E) (uLoc : ℤ → ℝ → E) (t₀ : ℝ) (i : ℤ) :
    semiLagrangianTransportPos x₀ dx flux lam dt PGlobal uLoc i =
      (slKineticCharPos flux lam PGlobal t₀ (cellMid x₀ dx i) (t₀ + dt) -
        slSteadyCharPos flux lam uLoc t₀ i (cellMid x₀ dx i) (t₀ + dt)) +
        slSteadyCharPos flux lam uLoc t₀ i (cellMid x₀ dx i) t₀ ∧
    semiLagrangianTransportNeg x₀ dx flux lam dt PGlobal uLoc i =
      (slKineticCharNeg flux lam PGlobal t₀ (cellMid x₀ dx i) (t₀ + dt) -
        slSteadyCharNeg flux lam uLoc t₀ i (cellMid x₀ dx i) (t₀ + dt)) +
        slSteadyCharNeg flux lam uLoc t₀ i (cellMid x₀ dx i) t₀ := by
  simp [semiLagrangianTransportPos, semiLagrangianTransportNeg,
    slKineticCharPos, slSteadyCharPos, slKineticCharNeg, slSteadyCharNeg]

/-- Dual-mesh equilibrium reproduction of `uEq(y)` across `y ∈ ℝ` under `IsDualCellWellBalanced`. -/
theorem globalContinuousReconstruct_equilibrium {x₀ dx : ℝ} (hdx : 0 < dx)
    {avg : (ℝ → E) → ℤ → E} {P : ℤ → (ℤ → E) → ℝ → E} {uEq : ℝ → E}
    (hwb : IsDualCellWellBalanced x₀ dx avg P uEq) (y : ℝ) :
    globalContinuousReconstruct x₀ dx P (avg uEq) y = uEq y := by
  rw [globalContinuousReconstruct_def]
  have hy := Set.Ico_subset_Icc_self (mem_Ico_dualCellIndex x₀ hdx y)
  rcases (isDualCellWellBalanced_iff.mp hwb) (dualCellIndex x₀ dx y) y hy with ⟨hPj, hPsucc⟩
  rw [hPj, hPsucc, ← add_smul, sub_add_cancel, one_smul]

/-- Equilibrium invariance of `semiLagrangianTransportNeg` and `semiLagrangianTransportPos` for
all real `dt` and `lam` without any Courant number restriction. -/
theorem semiLagrangianTransport_equilibrium {x₀ dx : ℝ} (hdx : 0 < dx) (flux : E → E)
    (lam dt : ℝ) {avg : (ℝ → E) → ℤ → E} {P : ℤ → (ℤ → E) → ℝ → E}
    {uLoc : (ℤ → E) → ℤ → ℝ → E} {uEq : ℝ → E}
    (hwb : IsDualCellWellBalanced x₀ dx avg P uEq) {i : ℤ} (huLoc : uLoc (avg uEq) i = uEq) :
    semiLagrangianTransportNeg x₀ dx flux lam dt
        (globalContinuousReconstruct x₀ dx P (avg uEq)) (uLoc (avg uEq)) i =
      kineticEqNeg flux lam (uEq (cellMid x₀ dx i)) ∧
    semiLagrangianTransportPos x₀ dx flux lam dt
        (globalContinuousReconstruct x₀ dx P (avg uEq)) (uLoc (avg uEq)) i =
      kineticEqPos flux lam (uEq (cellMid x₀ dx i)) := by
  dsimp only [semiLagrangianTransportNeg, semiLagrangianTransportPos]
  rw [huLoc, globalContinuousReconstruct_equilibrium hdx hwb (cellMid x₀ dx i + lam * dt),
    globalContinuousReconstruct_equilibrium hdx hwb (cellMid x₀ dx i - lam * dt),
    sub_self, zero_add, sub_self, zero_add]
  exact ⟨rfl, rfl⟩

/-- Combined grid semi-Lagrangian kinetic transport operator `T_1^{SL}(Δt)`. -/
noncomputable def semiLagrangianKineticTransport (flux : E → E) (x₀ dx lam : ℝ)
    (P : ℤ → (ℤ → E) → ℝ → E) (uLoc : (ℤ → E) → ℤ → ℝ → E) (dt : ℝ)
    (f : (ℤ → E) × (ℤ → E)) : (ℤ → E) × (ℤ → E) :=
  let uBar : ℤ → E := fun j ↦ f.1 j + f.2 j
  let PGlobal := globalContinuousReconstruct x₀ dx P uBar
  (semiLagrangianTransportNeg x₀ dx flux lam dt PGlobal (uLoc uBar),
   semiLagrangianTransportPos x₀ dx flux lam dt PGlobal (uLoc uBar))

/-- Relational step predicate for the first-order semi-Lagrangian kinetic scheme on `{1, ..., Nx}`
without localization sets or uniqueness hypotheses. -/
def IsSemiLagrangianStep {m : ℕ} (B : BalanceLaw m) (x₀ dx : ℝ) (Nx : ℤ) (lam omega dt : ℝ)
    (avg : (ℝ → State m) → ℤ → State m) (P : ℤ → (ℤ → State m) → ℝ → State m)
    (uLoc : (ℤ → State m) → ℤ → ℝ → State m) (uBar uNext : ℤ → State m) : Prop :=
  let fInit := (fun j ↦ kineticEqNeg B.flux lam (uBar j), fun j ↦ kineticEqPos B.flux lam (uBar j))
  let fStar := semiLagrangianKineticTransport B.flux x₀ dx lam P uLoc dt fInit
  ∃ uNextStar : ℤ → State m,
    ∀ i ∈ Finset.Icc (1 : ℤ) Nx,
      IsCrankNicolsonSourceSol B.source dt (cellMid x₀ dx i)
        (fStar.1 i + fStar.2 i) (avg (uLoc uBar i) i) (uNextStar i) ∧
      uNext i =
        kineticProjectionNeg B.flux lam omega (fStar.1 i) (fStar.1 i + fStar.2 i) (uNextStar i) +
        kineticProjectionPos B.flux lam omega (fStar.2 i) (fStar.1 i + fStar.2 i) (uNextStar i)

/-- Unconditional relational equilibrium preservation of `IsSemiLagrangianStep` at
`(avg uEq, avg uEq)` for any stationary solution `uEq ∈ family`, `0 < dx`, and all real `lam` and
`dt`, without Courant or Crank-Nicolson uniqueness restrictions. -/
theorem isSemiLagrangianStep_equilibrium {m : ℕ} (B : BalanceLaw m)
    {family : Set (ℝ → State m)} {uEq : ℝ → State m}
    (huEqStat : B.IsStationarySolution uEq) (huEqFam : uEq ∈ family)
    {x₀ dx : ℝ} (hdx : 0 < dx) (Nx : ℤ) (lam omega dt : ℝ)
    {avg : (ℝ → State m) → ℤ → State m} {P : ℤ → (ℤ → State m) → ℝ → State m}
    (hrec : HasUniqueCellAvgRecovery family avg)
    (hwb : IsDualCellWellBalanced x₀ dx avg P uEq)
    (havg : ∀ i ∈ Finset.Icc (1 : ℤ) Nx, avg uEq i = uEq (cellMid x₀ dx i)) :
    IsSemiLagrangianStep B x₀ dx Nx lam omega dt avg P
      (localStationary {v ∈ family | B.IsStationarySolution v} avg) (avg uEq) (avg uEq) := by
  have hrec' : HasUniqueCellAvgRecovery {v ∈ family | B.IsStationarySolution v} avg :=
    (hasUniqueCellAvgRecovery_def _ _).mpr fun i _ hu₁ _ hu₂ h ↦
      (hasUniqueCellAvgRecovery_def _ _).mp hrec i _ hu₁.1 _ hu₂.1 h
  have huLoc := localStationary_eq_of_mem hrec' ⟨huEqFam, huEqStat⟩
  refine ⟨avg uEq, fun i hi ↦ ?_⟩
  obtain ⟨hfN, hfP⟩ := semiLagrangianTransport_equilibrium hdx B.flux lam dt hwb (huLoc i)
  dsimp only [semiLagrangianKineticTransport]
  rw [show (fun j ↦ kineticEqNeg B.flux lam (avg uEq j) + kineticEqPos B.flux lam (avg uEq j)) =
      avg uEq from funext fun j ↦ kineticEqNeg_add_kineticEqPos B.flux lam (avg uEq j),
    hfN, hfP, ← havg i hi, kineticEqNeg_add_kineticEqPos, huLoc i,
    kineticProjectionNeg_equilibrium, kineticProjectionPos_equilibrium,
    kineticEqNeg_add_kineticEqPos]
  exact ⟨isCrankNicolsonSourceSol_equilibrium B.source dt (cellMid x₀ dx i) (avg uEq i), rfl⟩

/-- First-order semi-Lagrangian well-balanced kinetic relaxation scheme `S_1^{SL}(Δt)`. -/
noncomputable def semiLagrangianScheme {m : ℕ} (B : BalanceLaw m) (x₀ dx lam omega : ℝ)
    (D : ℤ → Set (State m)) (avg : (ℝ → State m) → ℤ → State m)
    (P : ℤ → (ℤ → State m) → ℝ → State m) (uLoc : (ℤ → State m) → ℤ → ℝ → State m)
    (dt : ℝ) (uBar : ℤ → State m) : ℤ → State m :=
  let fInit := (fun j ↦ kineticEqNeg B.flux lam (uBar j), fun j ↦ kineticEqPos B.flux lam (uBar j))
  let fStar := semiLagrangianKineticTransport B.flux x₀ dx lam P uLoc dt fInit
  let fNext := relaxationSourceStep B.flux B.source D (cellMid x₀ dx)
    (fun i ↦ avg (uLoc uBar i) i) lam omega dt fStar
  fun i ↦ fNext.1 i + fNext.2 i

/-- Equilibrium invariance of `semiLagrangianScheme` on `{1, ..., Nx}` for any dual-cell
well-balanced reconstruction `P` and local stationary recovery `uLoc`. -/
theorem semiLagrangianScheme_equilibrium {m : ℕ} {B : BalanceLaw m} {x₀ dx : ℝ} (hdx : 0 < dx)
    (Nx : ℤ) (lam omega dt : ℝ) (D : ℤ → Set (State m))
    {avg : (ℝ → State m) → ℤ → State m} {P : ℤ → (ℤ → State m) → ℝ → State m}
    {uLoc : (ℤ → State m) → ℤ → ℝ → State m} {uEq : ℝ → State m}
    (hwb : IsDualCellWellBalanced x₀ dx avg P uEq)
    (huLoc : ∀ i ∈ Finset.Icc (1 : ℤ) Nx, uLoc (avg uEq) i = uEq)
    (havg : ∀ i ∈ Finset.Icc (1 : ℤ) Nx, avg uEq i = uEq (cellMid x₀ dx i))
    (huniq : ∀ i ∈ Finset.Icc (1 : ℤ) Nx, ∀ w ∈ D i,
      IsCrankNicolsonSourceSol B.source dt (cellMid x₀ dx i) (avg uEq i) (avg uEq i) w →
        w = avg uEq i) :
    ∀ i ∈ Finset.Icc (1 : ℤ) Nx,
      semiLagrangianScheme B x₀ dx lam omega D avg P uLoc dt (avg uEq) i = avg uEq i := by
  intro i hi
  obtain ⟨hfN, hfP⟩ := semiLagrangianTransport_equilibrium hdx B.flux lam dt hwb (huLoc i hi)
  unfold semiLagrangianScheme semiLagrangianKineticTransport; dsimp only
  rw [show (fun j ↦ kineticEqNeg B.flux lam (avg uEq j) + kineticEqPos B.flux lam (avg uEq j)) =
      avg uEq from funext fun j ↦ kineticEqNeg_add_kineticEqPos B.flux lam (avg uEq j),
    relaxationSourceStep_def]; dsimp only
  rw [hfN, hfP, ← havg i hi, kineticEqNeg_add_kineticEqPos, huLoc i hi,
    crankNicolsonSourceStep_equilibrium _ _ _ _ _ (huniq i hi),
    kineticProjectionNeg_equilibrium, kineticProjectionPos_equilibrium,
    kineticEqNeg_add_kineticEqPos]

/-- Exact well-balancedness of `semiLagrangianScheme` (`S_1^{SL}(Δt)`) on `{1, ..., Nx}` with
`wbReconstruct` and `localStationary` over `{v ∈ family | B.IsStationarySolution v}` for every
stationary solution `uEq ∈ family`. -/
theorem semiLagrangianScheme_wellBalanced {m : ℕ} {B : BalanceLaw m} {x₀ dx : ℝ} (hdx : 0 < dx)
    (Nx : ℤ) (lam omega dt : ℝ) (D : ℤ → Set (State m))
    {avg : (ℝ → State m) → ℤ → State m} {Q : ℤ → (ℤ → State m) → ℝ → State m}
    {family : Set (ℝ → State m)} {uEq : ℝ → State m}
    (huEqStat : B.IsStationarySolution uEq) (huEqFam : uEq ∈ family)
    (hrec : HasUniqueCellAvgRecovery family avg)
    (hQ : IsZeroExactReconstruction Q)
    (havg : ∀ i ∈ Finset.Icc (1 : ℤ) Nx, avg uEq i = uEq (cellMid x₀ dx i))
    (huniq : ∀ i ∈ Finset.Icc (1 : ℤ) Nx, ∀ w ∈ D i,
      IsCrankNicolsonSourceSol B.source dt (cellMid x₀ dx i) (avg uEq i) (avg uEq i) w →
        w = avg uEq i) :
    ∀ i ∈ Finset.Icc (1 : ℤ) Nx,
      semiLagrangianScheme B x₀ dx lam omega D avg
        (wbReconstruct {v ∈ family | B.IsStationarySolution v} avg Q)
        (localStationary {v ∈ family | B.IsStationarySolution v} avg) dt (avg uEq) i =
        avg uEq i := by
  have hrec' : HasUniqueCellAvgRecovery {v ∈ family | B.IsStationarySolution v} avg :=
    (hasUniqueCellAvgRecovery_def _ _).mpr fun i _ hu₁ _ hu₂ h ↦
      (hasUniqueCellAvgRecovery_def _ _).mp hrec i _ hu₁.1 _ hu₂.1 h
  exact semiLagrangianScheme_equilibrium hdx Nx lam omega dt D
    ((isGlobalWellBalanced_wbReconstruct hQ hrec'
      ⟨huEqFam, huEqStat⟩).isDualCellWellBalanced x₀ dx)
    (fun i _ ↦ localStationary_eq_of_mem hrec' ⟨huEqFam, huEqStat⟩ i) havg huniq

/-- Functional well-balancedness of `semiLagrangianScheme` on `{1, ..., Nx}` under cellwise local
Lipschitz continuity of `B.source` on `D i` with `|dt| * L i < 2` and zero Courant restriction. -/
theorem semiLagrangianScheme_wellBalanced_of_lipschitzOn {m : ℕ} {B : BalanceLaw m}
    {x₀ dx : ℝ} (hdx : 0 < dx) (Nx : ℤ) (lam omega dt : ℝ) (D : ℤ → Set (State m))
    {avg : (ℝ → State m) → ℤ → State m} {Q : ℤ → (ℤ → State m) → ℝ → State m}
    {family : Set (ℝ → State m)} {uEq : ℝ → State m}
    (huEqStat : B.IsStationarySolution uEq) (huEqFam : uEq ∈ family)
    (hrec : HasUniqueCellAvgRecovery family avg)
    (hQ : IsZeroExactReconstruction Q)
    (havg : ∀ i ∈ Finset.Icc (1 : ℤ) Nx, avg uEq i = uEq (cellMid x₀ dx i))
    {L : ℤ → ℝ} (huEqMem : ∀ i ∈ Finset.Icc (1 : ℤ) Nx, avg uEq i ∈ D i)
    (hlip : ∀ i ∈ Finset.Icc (1 : ℤ) Nx, ∀ a ∈ D i, ∀ b ∈ D i,
      ‖B.source a (cellMid x₀ dx i) - B.source b (cellMid x₀ dx i)‖ ≤ L i * ‖a - b‖)
    (hstep : ∀ i ∈ Finset.Icc (1 : ℤ) Nx, |dt| * L i < 2) :
    ∀ i ∈ Finset.Icc (1 : ℤ) Nx,
      semiLagrangianScheme B x₀ dx lam omega D avg
        (wbReconstruct {v ∈ family | B.IsStationarySolution v} avg Q)
        (localStationary {v ∈ family | B.IsStationarySolution v} avg) dt (avg uEq) i =
        avg uEq i :=
  semiLagrangianScheme_wellBalanced hdx Nx lam omega dt D huEqStat huEqFam hrec hQ havg
    fun i hi _ hw hsol ↦
      eq_of_isCrankNicolsonSourceSol_on hw (huEqMem i hi) (hlip i hi) (hstep i hi) hsol
        (isCrankNicolsonSourceSol_equilibrium B.source dt (cellMid x₀ dx i) (avg uEq i))

/-- One-point Gauss-Legendre midpoint specialization of `semiLagrangianScheme_wellBalanced`. -/
theorem semiLagrangianScheme_midpoint_wellBalanced {m : ℕ} {B : BalanceLaw m} {x₀ dx : ℝ}
    (hdx : 0 < dx) (Nx : ℤ) (lam omega dt : ℝ) (D : ℤ → Set (State m))
    {Q : ℤ → (ℤ → State m) → ℝ → State m} {family : Set (ℝ → State m)} {uEq : ℝ → State m}
    (huEqStat : B.IsStationarySolution uEq) (huEqFam : uEq ∈ family)
    (hrec : HasUniqueCellAvgRecovery family (quadCellAvg x₀ dx (gaussLegendreUnitRule 0)))
    (hQ : IsZeroExactReconstruction Q)
    (huniq : ∀ i ∈ Finset.Icc (1 : ℤ) Nx, ∀ w ∈ D i,
      IsCrankNicolsonSourceSol B.source dt (cellMid x₀ dx i)
        (uEq (cellMid x₀ dx i)) (uEq (cellMid x₀ dx i)) w → w = uEq (cellMid x₀ dx i)) :
    ∀ i ∈ Finset.Icc (1 : ℤ) Nx,
      semiLagrangianScheme B x₀ dx lam omega D (quadCellAvg x₀ dx (gaussLegendreUnitRule 0))
        (wbReconstruct {v ∈ family | B.IsStationarySolution v}
          (quadCellAvg x₀ dx (gaussLegendreUnitRule 0)) Q)
        (localStationary {v ∈ family | B.IsStationarySolution v}
          (quadCellAvg x₀ dx (gaussLegendreUnitRule 0))) dt
        (quadCellAvg x₀ dx (gaussLegendreUnitRule 0) uEq) i =
      quadCellAvg x₀ dx (gaussLegendreUnitRule 0) uEq i :=
  semiLagrangianScheme_wellBalanced hdx Nx lam omega dt D huEqStat huEqFam hrec hQ
    (fun i _ ↦ quadCellAvg_gaussLegendreUnitRule_zero x₀ dx uEq i)
    (fun i hi ↦ by simpa only [quadCellAvg_gaussLegendreUnitRule_zero] using huniq i hi)

/-- Multi-step and Strang-splitting equilibrium invariance of the semi-Lagrangian schemes. -/
theorem semiLagrangianStrang_iterate_equilibrium {m : ℕ} {B : BalanceLaw m} {x₀ dx : ℝ}
    (hdx : 0 < dx) (lam : ℝ) (omegaOf : ℝ → ℝ) (dt : ℝ) (D : ℤ → Set (State m))
    {P : ℤ → (ℤ → State m) → ℝ → State m} {uLoc : (ℤ → State m) → ℤ → ℝ → State m}
    {uEq : ℝ → State m}
    (hwb : IsDualCellWellBalanced x₀ dx (quadCellAvg x₀ dx (gaussLegendreUnitRule 0)) P uEq)
    (huLoc : ∀ i : ℤ, uLoc (quadCellAvg x₀ dx (gaussLegendreUnitRule 0) uEq) i = uEq)
    (huniq : ∀ i : ℤ, ∀ w ∈ D i,
      IsCrankNicolsonSourceSol B.source dt (cellMid x₀ dx i)
        (uEq (cellMid x₀ dx i)) (uEq (cellMid x₀ dx i)) w → w = uEq (cellMid x₀ dx i)) (N : ℕ) :
    (semiLagrangianScheme B x₀ dx lam (omegaOf dt) D
      (quadCellAvg x₀ dx (gaussLegendreUnitRule 0)) P uLoc dt)^[N]
        (quadCellAvg x₀ dx (gaussLegendreUnitRule 0) uEq) =
      quadCellAvg x₀ dx (gaussLegendreUnitRule 0) uEq ∧
    (strangSplitStep (semiLagrangianKineticTransport B.flux x₀ dx lam P uLoc)
      (fun τ (f : (ℤ → State m) × (ℤ → State m)) ↦
        relaxationSourceStep B.flux B.source D (cellMid x₀ dx)
          (fun i ↦ quadCellAvg x₀ dx (gaussLegendreUnitRule 0)
            (uLoc (fun j ↦ f.1 j + f.2 j) i) i)
          lam (omegaOf τ) τ f) dt)^[N]
      (fun j ↦ kineticEqNeg B.flux lam (quadCellAvg x₀ dx (gaussLegendreUnitRule 0) uEq j),
       fun j ↦ kineticEqPos B.flux lam (quadCellAvg x₀ dx (gaussLegendreUnitRule 0) uEq j)) =
      (fun j ↦ kineticEqNeg B.flux lam (quadCellAvg x₀ dx (gaussLegendreUnitRule 0) uEq j),
       fun j ↦ kineticEqPos B.flux lam (quadCellAvg x₀ dx (gaussLegendreUnitRule 0) uEq j)) := by
  let avg : (ℝ → State m) → ℤ → State m := quadCellAvg x₀ dx (gaussLegendreUnitRule 0)
  have hsum : (fun j ↦ kineticEqNeg B.flux lam (avg uEq j) + kineticEqPos B.flux lam (avg uEq j)) =
      avg uEq := funext fun j ↦ kineticEqNeg_add_kineticEqPos B.flux lam (avg uEq j)
  have h1 : semiLagrangianScheme B x₀ dx lam (omegaOf dt) D avg P uLoc dt (avg uEq) = avg uEq := by
    refine funext fun i ↦ ?_
    obtain ⟨hfN, hfP⟩ := semiLagrangianTransport_equilibrium hdx B.flux lam dt hwb (huLoc i)
    unfold semiLagrangianScheme semiLagrangianKineticTransport; dsimp only
    rw [hsum, relaxationSourceStep_def]; dsimp only
    have havg_i : avg uEq i = uEq (cellMid x₀ dx i) :=
      quadCellAvg_gaussLegendreUnitRule_zero x₀ dx uEq i
    have huniq_i : ∀ w ∈ D i,
        IsCrankNicolsonSourceSol B.source dt (cellMid x₀ dx i) (avg uEq i) (avg uEq i) w →
          w = avg uEq i := by simpa [avg] using huniq i
    rw [hfN, hfP, ← havg_i, kineticEqNeg_add_kineticEqPos, huLoc i,
      crankNicolsonSourceStep_equilibrium _ _ _ _ _ huniq_i,
      kineticProjectionNeg_equilibrium, kineticProjectionPos_equilibrium,
      kineticEqNeg_add_kineticEqPos]
  let φT := semiLagrangianKineticTransport B.flux x₀ dx lam P uLoc
  let φR := fun τ (f : (ℤ → State m) × (ℤ → State m)) ↦
    relaxationSourceStep B.flux B.source D (cellMid x₀ dx)
      (fun i ↦ avg (uLoc (fun j ↦ f.1 j + f.2 j) i) i) lam (omegaOf τ) τ f
  let fEq := (fun j ↦ kineticEqNeg B.flux lam (avg uEq j),
    fun j ↦ kineticEqPos B.flux lam (avg uEq j))
  have hT : φT (dt / 2) fEq = fEq := by
    dsimp only [φT, fEq, semiLagrangianKineticTransport]; rw [hsum]
    refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
    · dsimp only; rw [(semiLagrangianTransport_equilibrium hdx B.flux lam (dt / 2) hwb (huLoc i)).1]
      simp [avg]
    · dsimp only; rw [(semiLagrangianTransport_equilibrium hdx B.flux lam (dt / 2) hwb (huLoc i)).2]
      simp [avg]
  have hR : φR dt fEq = fEq := by
    dsimp only [φR, fEq]
    rw [hsum, show (fun k ↦ avg (uLoc (avg uEq) k) k) = avg uEq from
      funext fun k ↦ by rw [huLoc k]]
    refine relaxationSourceStep_equilibrium B.flux B.source D (cellMid x₀ dx) (avg uEq)
      lam (omegaOf dt) dt fun i ↦ ?_
    simpa [avg] using huniq i
  exact ⟨Function.IsFixedPt.iterate h1 N, strangSplitStep_iterate_eq_self_of_fixed hT hR N⟩

/-! ### High-Order Multi-Node Quadrature Semi-Lagrangian Transport and Scheme -/

/-- Multi-node quadrature negative-velocity semi-Lagrangian fluctuation transport. -/
noncomputable def quadSemiLagrangianTransportNeg {M : ℕ} (x₀ dx : ℝ) (quad : UnitRule M)
    (flux : E → E) (lam dt : ℝ) (PGlobal : ℝ → E) (uLoc : ℤ → ℝ → E) (i : ℤ) : E :=
  quadCellAvg x₀ dx quad
    (fun x ↦ kineticEqNeg flux lam (PGlobal (x + lam * dt)) -
      kineticEqNeg flux lam (uLoc i (x + lam * dt)) + kineticEqNeg flux lam (uLoc i x)) i

/-- Multi-node quadrature positive-velocity semi-Lagrangian fluctuation transport. -/
noncomputable def quadSemiLagrangianTransportPos {M : ℕ} (x₀ dx : ℝ) (quad : UnitRule M)
    (flux : E → E) (lam dt : ℝ) (PGlobal : ℝ → E) (uLoc : ℤ → ℝ → E) (i : ℤ) : E :=
  quadCellAvg x₀ dx quad
    (fun x ↦ kineticEqPos flux lam (PGlobal (x - lam * dt)) -
      kineticEqPos flux lam (uLoc i (x - lam * dt)) + kineticEqPos flux lam (uLoc i x)) i

@[simp] theorem quadSemiLagrangianTransportNeg_gaussLegendreUnitRule_zero (x₀ dx : ℝ)
    (flux : E → E) (lam dt : ℝ) (PGlobal : ℝ → E) (uLoc : ℤ → ℝ → E) (i : ℤ) :
    quadSemiLagrangianTransportNeg x₀ dx (gaussLegendreUnitRule 0) flux lam dt PGlobal uLoc i =
      semiLagrangianTransportNeg x₀ dx flux lam dt PGlobal uLoc i := by
  rw [quadSemiLagrangianTransportNeg, quadCellAvg_gaussLegendreUnitRule_zero]; rfl

@[simp] theorem quadSemiLagrangianTransportPos_gaussLegendreUnitRule_zero (x₀ dx : ℝ)
    (flux : E → E) (lam dt : ℝ) (PGlobal : ℝ → E) (uLoc : ℤ → ℝ → E) (i : ℤ) :
    quadSemiLagrangianTransportPos x₀ dx (gaussLegendreUnitRule 0) flux lam dt PGlobal uLoc i =
      semiLagrangianTransportPos x₀ dx flux lam dt PGlobal uLoc i := by
  rw [quadSemiLagrangianTransportPos, quadCellAvg_gaussLegendreUnitRule_zero]; rfl

/-- Semi-Lagrangian kinetic relaxation scheme with `M`-node quadrature cell averaging. -/
noncomputable def quadSemiLagrangianScheme {M m : ℕ} (B : BalanceLaw m) (x₀ dx : ℝ)
    (quad : UnitRule M) (lam omega : ℝ) (D : ℤ → Set (State m))
    (P : ℤ → (ℤ → State m) → ℝ → State m) (uLoc : (ℤ → State m) → ℤ → ℝ → State m)
    (dt : ℝ) (uBar : ℤ → State m) : ℤ → State m :=
  let PGlobal := globalContinuousReconstruct x₀ dx P uBar
  let fStar := (quadSemiLagrangianTransportNeg x₀ dx quad B.flux lam dt PGlobal (uLoc uBar),
    quadSemiLagrangianTransportPos x₀ dx quad B.flux lam dt PGlobal (uLoc uBar))
  let fNext := relaxationSourceStep B.flux B.source D (cellMid x₀ dx)
    (fun i ↦ quadCellAvg x₀ dx quad (uLoc uBar i) i) lam omega dt fStar
  fun i ↦ fNext.1 i + fNext.2 i

/-- Exact well-balancedness of `quadSemiLagrangianScheme` on `{1, ..., Nx}` for any stationary
solution `uEq ∈ family` and any `M`-node quadrature rule `quad : UnitRule M` without Courant or
weight-sum restrictions. -/
theorem quadSemiLagrangianScheme_wellBalanced {M m : ℕ} {B : BalanceLaw m} {x₀ dx : ℝ}
    (hdx : 0 < dx) (Nx : ℤ) (quad : UnitRule M) (lam omega dt : ℝ) (D : ℤ → Set (State m))
    {Q : ℤ → (ℤ → State m) → ℝ → State m} {family : Set (ℝ → State m)} {uEq : ℝ → State m}
    (huEqStat : B.IsStationarySolution uEq) (huEqFam : uEq ∈ family)
    (hrec : HasUniqueCellAvgRecovery family (quadCellAvg x₀ dx quad))
    (hQ : IsZeroExactReconstruction Q)
    (huniq : ∀ i ∈ Finset.Icc (1 : ℤ) Nx, ∀ w ∈ D i,
      IsCrankNicolsonSourceSol B.source dt (cellMid x₀ dx i)
        (quadCellAvg x₀ dx quad uEq i) (quadCellAvg x₀ dx quad uEq i) w →
        w = quadCellAvg x₀ dx quad uEq i) :
    ∀ i ∈ Finset.Icc (1 : ℤ) Nx,
      quadSemiLagrangianScheme B x₀ dx quad lam omega D
        (wbReconstruct {v ∈ family | B.IsStationarySolution v} (quadCellAvg x₀ dx quad) Q)
        (localStationary {v ∈ family | B.IsStationarySolution v} (quadCellAvg x₀ dx quad)) dt
        (quadCellAvg x₀ dx quad uEq) i = quadCellAvg x₀ dx quad uEq i := by
  let avg : (ℝ → State m) → ℤ → State m := quadCellAvg x₀ dx quad
  have hrec' : HasUniqueCellAvgRecovery {v ∈ family | B.IsStationarySolution v} avg :=
    (hasUniqueCellAvgRecovery_def _ _).mpr fun i _ hu₁ _ hu₂ h ↦
      (hasUniqueCellAvgRecovery_def _ _).mp hrec i _ hu₁.1 _ hu₂.1 h
  have hwb : IsDualCellWellBalanced x₀ dx avg
      (wbReconstruct {v ∈ family | B.IsStationarySolution v} avg Q) uEq :=
    (isGlobalWellBalanced_wbReconstruct hQ hrec'
      ⟨huEqFam, huEqStat⟩).isDualCellWellBalanced x₀ dx
  have huLoc := localStationary_eq_of_mem hrec' ⟨huEqFam, huEqStat⟩
  have huLocFn :
      localStationary {v ∈ family | B.IsStationarySolution v} avg (avg uEq) = fun _ ↦ uEq :=
    funext huLoc
  have hP := globalContinuousReconstruct_equilibrium hdx hwb
  intro i hi
  have hfN : quadSemiLagrangianTransportNeg x₀ dx quad B.flux lam dt
      (globalContinuousReconstruct x₀ dx
        (wbReconstruct {v ∈ family | B.IsStationarySolution v} avg Q) (avg uEq))
      (fun _ ↦ uEq) i =
      quadCellAvg x₀ dx quad (fun x ↦ kineticEqNeg B.flux lam (uEq x)) i := by
    unfold quadSemiLagrangianTransportNeg
    congr 2; ext x; rw [hP (x + lam * dt), sub_self, zero_add]
  have hfP : quadSemiLagrangianTransportPos x₀ dx quad B.flux lam dt
      (globalContinuousReconstruct x₀ dx
        (wbReconstruct {v ∈ family | B.IsStationarySolution v} avg Q) (avg uEq))
      (fun _ ↦ uEq) i =
      quadCellAvg x₀ dx quad (fun x ↦ kineticEqPos B.flux lam (uEq x)) i := by
    unfold quadSemiLagrangianTransportPos
    congr 2; ext x; rw [hP (x - lam * dt), sub_self, zero_add]
  have hsum : quadCellAvg x₀ dx quad (fun x ↦ kineticEqNeg B.flux lam (uEq x)) i +
      quadCellAvg x₀ dx quad (fun x ↦ kineticEqPos B.flux lam (uEq x)) i = avg uEq i := by
    rw [quadCellAvg_apply, quadCellAvg_apply, ← Finset.sum_add_distrib]
    simp_rw [← smul_add, kineticEqNeg_add_kineticEqPos]
    exact (quadCellAvg_apply x₀ dx quad uEq i).symm
  unfold quadSemiLagrangianScheme; rw [relaxationSourceStep_def]; dsimp only
  rw [huLocFn, hfN, hfP, hsum, crankNicolsonSourceStep_equilibrium _ _ _ _ _ (huniq i hi)]
  exact kineticProjection_sum_equilibrium B.flux lam omega hsum

end SemiLagrangian

end Papers.arxiv_2605_25887
