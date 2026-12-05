module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Runlong Yu, "Finite-Window Computational
   Anti-Phantom Theorems for Scale-Critical Navier-Stokes Defects", arXiv:2606.15456 (v1),
   https://arxiv.org/abs/2606.15456. Original paper copyright (c) 2026 Runlong Yu, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.IncompressibleNavierStokesRegularity.Defs
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.MeasureTheory.Function.Holder
public import TauCeti.Analysis.Fourier.RieszTransform.Basic
public import TauCeti.MeasureTheory.Function.Lp.ExtendByZero
public import TauCeti.MeasureTheory.Function.Lp.Holder
public import TauCeti.MeasureTheory.Function.Lp.Operator.Extension
public import TauCeti.MeasureTheory.Function.Lp.Restriction

/-!
# Normalized 3D Parabolic Pressure-Source Geometry and Double Riesz Estimates

This module formalizes the normalized three-dimensional parabolic cylinder geometry, smooth
spatial cutoffs, scale-critical Bochner $L^{3/2}$ and $L^3$ spaces, the whole-space real double
Riesz transform $R_i R_j$ on $L^{3/2}(\mathbb{R}^3)$, and the four-part concrete pressure-source
mismatch decomposition from Runlong Yu, *Finite-Window Computational Anti-Phantom Theorems for
Scale-Critical Navier-Stokes Defects* (`arXiv:2606.15456v1`), proved under standard Lean axioms.

Building on `IncompressibleNavierStokes.Vec3`, `IncompressibleNavierStokes.unitBall`, and
`IncompressibleNavierStokes.unitParabolicCyl`, we define the concentric balls
$B_{1/2} \subset B_{3/4} \subset B_1$, the separated cutoff annulus
$A_{3/4,1} = B_1 \setminus B_{3/4}$, smooth compactly supported cutoffs `NormalizedCutoff`
equal to $1$ on $B_{3/4}$ (inhabited via `ContDiffBump`), the Bochner spaces
$X_{\mathrm{src}} = L^{3/2}(I; L^{3/2}(B_1))^{3 \times 3}$ and
$Y_{\mathrm{prs}} = L^{3/2}(I; L^{3/2}(B_{1/2}))$, and the localized double Riesz pressure operator
`rieszPressureCLM` constructed from `TauCeti.rieszTransform` and
`ContinuousLinearMap.strongTypeExtension`. We then establish the four-term decomposition of the
concrete pressure-source mismatch into cutoff commutator, active source residual, clean projection
tail, and harmonic gauge residual together with their fixed-geometry, quadratic-commutator,
Calderón-Zygmund, and harmonic-tail bounds.

## Main declarations

- `Papers.«arxiv-2606.15456».ballOne`, `Papers.«arxiv-2606.15456».ballThreeQuarters`,
  `Papers.«arxiv-2606.15456».ballHalf`, `Papers.«arxiv-2606.15456».annulus341`,
  `Papers.«arxiv-2606.15456».unitTimeInterval`, `Papers.«arxiv-2606.15456».unitParabolicCylinder`,
  `Papers.«arxiv-2606.15456».NormalizedCutoff`,
  `Papers.«arxiv-2606.15456».canonicalNormalizedCutoff`: normalized 3D geometry and smooth cutoffs.
- `Papers.«arxiv-2606.15456».PressureObsSpace`, `Papers.«arxiv-2606.15456».SourceTensorSpace`,
  `Papers.«arxiv-2606.15456».AnnularTensorSpace`, `Papers.«arxiv-2606.15456».VelSpaceB1`,
  `Papers.«arxiv-2606.15456».VelSpaceAnnulus`, `Papers.«arxiv-2606.15456».realDoubleRieszLp32`,
  `Papers.«arxiv-2606.15456».rieszPressureCLM`, `Papers.«arxiv-2606.15456».rieszBoundConst`:
  Bochner spaces and $L^{3/2}$ double Riesz pressure operator.
- `Papers.«arxiv-2606.15456».quadVelTensor`, `Papers.«arxiv-2606.15456».cleanSourceTensor`,
  `Papers.«arxiv-2606.15456».activeLocalizedPressure`,
  `Papers.«arxiv-2606.15456».cleanActivePressure`,
  `Papers.«arxiv-2606.15456».concretePressureMismatch`,
  `Papers.«arxiv-2606.15456».concretePressureErr`: quadratic velocity tensor, active and clean
  pressures, and concrete pressure-source mismatch.
- `Papers.«arxiv-2606.15456».cutoffCommutator`, `Papers.«arxiv-2606.15456».activeSourceResidual`,
  `Papers.«arxiv-2606.15456».cleanProjResidual`, `Papers.«arxiv-2606.15456».harmResidualDirect`,
  `Papers.«arxiv-2606.15456».harmResidualObs`, `Papers.«arxiv-2606.15456».activeSourceMismatch`:
  the four pressure-source mismatch components and active covariance mismatch.
- `Papers.«arxiv-2606.15456».concretePressureMismatch_eq_sum`,
  `Papers.«arxiv-2606.15456».concretePressureErr_le_sum`,
  `Papers.«arxiv-2606.15456».norm_cutoffCommutator_le`,
  `Papers.«arxiv-2606.15456».norm_cutoffCommutator_quadVelTensor_le`,
  `Papers.«arxiv-2606.15456».activeSourceResidual_eq`,
  `Papers.«arxiv-2606.15456».norm_activeSourceResidual_le`,
  `Papers.«arxiv-2606.15456».norm_cleanProjResidual_le`,
  `Papers.«arxiv-2606.15456».norm_cleanProjResidual_le_source`,
  `Papers.«arxiv-2606.15456».norm_harmResidualDirect`,
  `Papers.«arxiv-2606.15456».norm_harmResidualObs_le`,
  `Papers.«arxiv-2606.15456».norm_harmResidualObs_le_source`: decomposition identities and norm
  bounds for all four pressure-source components.

## Source correspondence

- `\label{def:normalized-pressure-source-geometry}`: `ballOne`, `ballThreeQuarters`, `ballHalf`,
  `annulus341`, `unitTimeInterval`, `unitParabolicCylinder`, `NormalizedCutoff`,
  `canonicalNormalizedCutoff`, `PressureObsSpace`, `SourceEntrySpace`, `SourceTensorSpace`,
  `rieszPressureCLM`, `quadVelTensor`, `cleanSourceTensor`, `activeLocalizedPressure`,
  `cleanActivePressure`
- `\label{def:concrete-pressure-source-mismatch}`: `concretePressureMismatch`,
  `concretePressureErr`
- `\label{lem:pressure-source-mismatch-decomposition}`: `cutoffCommutator`, `activeSourceResidual`,
  `cleanProjResidual`, `harmResidualDirect`, `concretePressureMismatch_eq_sum`,
  `concretePressureErr_le_sum`
- `\label{lem:fixed-geometry-commutator-bound}`: `fixedGeomCommutatorConst`,
  `norm_cutoffCommutator_le`
- `\label{lem:quadratic-cutoff-riesz-commutator-bound}` (single-velocity core estimate):
  `quadraticCommutatorConst`, `norm_cutoffCommutator_quadVelTensor_le`
- `\label{def:active-covariance-mismatch}`: `activeSourceMismatch`
- `\label{lem:active-residual-source-decomposition}`: `activeSourceResidual_eq`,
  `norm_activeSourceResidual_le`
- `\label{ass:bounded-clean-pressure-projection}`, `\label{def:clean-projection-residual-tail}`:
  `cleanProjResidual`
- `\label{lem:bounded-projection-tail-estimate}`: `norm_cleanProjResidual_le`,
  `norm_cleanProjResidual_le_source`
- `\label{ass:fixed-harmonic-pressure-observation-datum}`,
  `\label{def:harmonic-gauge-residual-pressure-source}`: `retainedHarmonicTail`,
  `harmResidualDirect`, `harmResidualObs`
- `\label{lem:fixed-window-harmonic-residual-bound}`: `norm_harmResidualDirect`,
  `norm_harmResidualObs_le`, `norm_harmResidualObs_le_source`
-/

public section

noncomputable section

namespace Papers.arxiv_2606_15456

open MeasureTheory Set Filter Metric IncompressibleNavierStokes
open scoped ENNReal NNReal Topology ContDiff

/-! ### 1. Normalized 3D Parabolic Geometry and Smooth Cutoff -/

/-- Open unit ball `B_1 = B(0, 1)` in `Vec3 = ℝ³`. -/
def ballOne : Set Vec3 := IncompressibleNavierStokes.unitBall 1

/-- Open ball `B_{3/4} = B(0, 3/4)` in `Vec3 = ℝ³`. -/
def ballThreeQuarters : Set Vec3 := IncompressibleNavierStokes.unitBall (3 / 4)

/-- Open observation ball `B_{1/2} = B(0, 1/2)` in `Vec3 = ℝ³`. -/
def ballHalf : Set Vec3 := IncompressibleNavierStokes.unitBall (1 / 2)

/-- Spatial cutoff annulus `A_{3/4,1} = B_1 \ B_{3/4}` in `Vec3 = ℝ³`. -/
def annulus341 : Set Vec3 := ballOne \ ballThreeQuarters

/-- Normalized unit backward time interval `I = (-1, 0)`. -/
def unitTimeInterval : Set ℝ := Set.Ioo (-1 : ℝ) 0

/-- Normalized unit parabolic cylinder `Q_1 = B_1 × (-1, 0)`. -/
def unitParabolicCylinder : Set Spacetime3 := IncompressibleNavierStokes.unitParabolicCyl 1

/-- Unfolding identity for `ballOne`. -/
theorem ballOne_def : ballOne = Metric.ball (0 : Vec3) 1 := by rfl

/-- Unfolding identity for `ballThreeQuarters`. -/
theorem ballThreeQuarters_def : ballThreeQuarters = Metric.ball (0 : Vec3) (3 / 4) := by rfl

/-- Unfolding identity for `ballHalf`. -/
theorem ballHalf_def : ballHalf = Metric.ball (0 : Vec3) (1 / 2) := by rfl

/-- Unfolding identity for `annulus341`. -/
theorem annulus341_def : annulus341 = ballOne \ ballThreeQuarters := by rfl

/-- Unfolding identity for `unitTimeInterval`. -/
theorem unitTimeInterval_def : unitTimeInterval = Set.Ioo (-1 : ℝ) 0 := by rfl

/-- Product characterization `Q_1 = B_1 × (-1, 0)` of `unitParabolicCylinder`. -/
theorem unitParabolicCylinder_eq_prod :
    unitParabolicCylinder = ballOne ×ˢ unitTimeInterval := by
  ext ⟨x, t⟩
  simp [unitParabolicCylinder, ballOne, unitTimeInterval]

/-- Inclusion `B_{1/2} ⊆ B_{3/4}`. -/
theorem ballHalf_subset_ballThreeQuarters : ballHalf ⊆ ballThreeQuarters := by
  rw [ballHalf_def, ballThreeQuarters_def]
  exact Metric.ball_subset_ball (by norm_num)

/-- Inclusion `B_{3/4} ⊆ B_1`. -/
theorem ballThreeQuarters_subset_ballOne : ballThreeQuarters ⊆ ballOne := by
  rw [ballThreeQuarters_def, ballOne_def]
  exact Metric.ball_subset_ball (by norm_num)

/-- Inclusion `B_{1/2} ⊆ B_1`. -/
theorem ballHalf_subset_ballOne : ballHalf ⊆ ballOne :=
  ballHalf_subset_ballThreeQuarters.trans ballThreeQuarters_subset_ballOne

/-- Inclusion `A_{3/4,1} ⊆ B_1`. -/
theorem annulus341_subset_ballOne : annulus341 ⊆ ballOne := by
  rw [annulus341_def]
  exact Set.sdiff_subset

/-- Separation of the pressure observation ball `B_{1/2}` from the cutoff annulus `A_{3/4,1}`. -/
theorem disjoint_ballHalf_annulus341 : Disjoint ballHalf annulus341 := by
  rw [annulus341_def]
  exact Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ hx₂.2 (ballHalf_subset_ballThreeQuarters hx₁)

/-- Measurability of `ballOne`. -/
@[measurability]
theorem measurableSet_ballOne : MeasurableSet ballOne := by
  rw [ballOne_def]; exact measurableSet_ball

/-- Measurability of `ballThreeQuarters`. -/
@[measurability]
theorem measurableSet_ballThreeQuarters : MeasurableSet ballThreeQuarters := by
  rw [ballThreeQuarters_def]; exact measurableSet_ball

/-- Measurability of `ballHalf`. -/
@[measurability]
theorem measurableSet_ballHalf : MeasurableSet ballHalf := by
  rw [ballHalf_def]; exact measurableSet_ball

/-- Measurability of `annulus341`. -/
@[measurability]
theorem measurableSet_annulus341 : MeasurableSet annulus341 := by
  rw [annulus341_def]
  exact measurableSet_ballOne.diff measurableSet_ballThreeQuarters

/-- Measurability of `unitTimeInterval`. -/
@[measurability]
theorem measurableSet_unitTimeInterval : MeasurableSet unitTimeInterval := by
  rw [unitTimeInterval_def]; exact measurableSet_Ioo

/-- Measurability of `unitParabolicCylinder`. -/
@[measurability]
theorem measurableSet_unitParabolicCylinder : MeasurableSet unitParabolicCylinder := by
  rw [unitParabolicCylinder_eq_prod]
  exact measurableSet_ballOne.prod measurableSet_unitTimeInterval

/-- Finite Lebesgue volume of `ballOne`. -/
theorem measure_ballOne_lt_top : volume ballOne < ⊤ := by
  rw [ballOne_def]; exact measure_ball_lt_top

/-- Finite Lebesgue volume of `ballThreeQuarters`. -/
theorem measure_ballThreeQuarters_lt_top : volume ballThreeQuarters < ⊤ := by
  rw [ballThreeQuarters_def]; exact measure_ball_lt_top

/-- Finite Lebesgue volume of `ballHalf`. -/
theorem measure_ballHalf_lt_top : volume ballHalf < ⊤ := by
  rw [ballHalf_def]; exact measure_ball_lt_top

/-- Finite Lebesgue volume of `annulus341`. -/
theorem measure_annulus341_lt_top : volume annulus341 < ⊤ :=
  (measure_mono annulus341_subset_ballOne).trans_lt measure_ballOne_lt_top

/-- Finite Lebesgue measure of `unitTimeInterval`. -/
theorem measure_unitTimeInterval_lt_top : volume unitTimeInterval < ⊤ := by
  rw [unitTimeInterval_def, Real.volume_Ioo]
  exact ENNReal.ofReal_lt_top

/-- Finite product Lebesgue measure of `unitParabolicCylinder`. -/
theorem measure_unitParabolicCylinder_lt_top : volume unitParabolicCylinder < ⊤ := by
  rw [unitParabolicCylinder_eq_prod, Measure.volume_eq_prod, Measure.prod_prod]
  exact ENNReal.mul_lt_top measure_ballOne_lt_top measure_unitTimeInterval_lt_top

/-- Scoped finite-measure instance on `volume.restrict ballOne`. -/
scoped instance instIsFiniteMeasureBallOne : IsFiniteMeasure (volume.restrict ballOne) :=
  isFiniteMeasure_restrict.mpr measure_ballOne_lt_top.ne

/-- Scoped finite-measure instance on `volume.restrict ballThreeQuarters`. -/
scoped instance instIsFiniteMeasureBallThreeQuarters :
    IsFiniteMeasure (volume.restrict ballThreeQuarters) :=
  isFiniteMeasure_restrict.mpr measure_ballThreeQuarters_lt_top.ne

/-- Scoped finite-measure instance on `volume.restrict ballHalf`. -/
scoped instance instIsFiniteMeasureBallHalf : IsFiniteMeasure (volume.restrict ballHalf) :=
  isFiniteMeasure_restrict.mpr measure_ballHalf_lt_top.ne

/-- Scoped finite-measure instance on `volume.restrict annulus341`. -/
scoped instance instIsFiniteMeasureAnnulus341 : IsFiniteMeasure (volume.restrict annulus341) :=
  isFiniteMeasure_restrict.mpr measure_annulus341_lt_top.ne

/-- Scoped finite-measure instance on `volume.restrict unitTimeInterval`. -/
scoped instance instIsFiniteMeasureUnitTimeInterval :
    IsFiniteMeasure (volume.restrict unitTimeInterval) :=
  isFiniteMeasure_restrict.mpr measure_unitTimeInterval_lt_top.ne

/-- Smooth spatial cutoff `η ∈ C_c^∞(B_1)` satisfying `η ≡ 1` on `B_{3/4}`. -/
structure NormalizedCutoff where
  /-- Underlying scalar function on `ℝ³`. -/
  toFun : Vec3 → ℝ
  /-- Smoothness `C^∞` on `ℝ³`. -/
  contDiff' : ContDiff ℝ (∞ : ℕ∞ω) toFun
  /-- Topological support contained in the open unit ball `B_1`. -/
  tsupport_subset' : tsupport toFun ⊆ ballOne
  /-- Unit plateau `η(x) = 1` on `B_{3/4}`. -/
  eq_one_on' : ∀ x ∈ ballThreeQuarters, toFun x = 1

/-- Function-like coercion for `NormalizedCutoff`. -/
instance instFunLikeNormalizedCutoff : FunLike NormalizedCutoff Vec3 ℝ where
  coe := NormalizedCutoff.toFun
  coe_injective η₁ η₂ h := by cases η₁; cases η₂; congr

@[ext]
theorem NormalizedCutoff.ext {η₁ η₂ : NormalizedCutoff} (h : ∀ x, η₁ x = η₂ x) : η₁ = η₂ :=
  DFunLike.ext η₁ η₂ h

/-- Smoothness `ContDiff ℝ (∞ : ℕ∞ω)` of a `NormalizedCutoff`. -/
theorem NormalizedCutoff.contDiff (η : NormalizedCutoff) : ContDiff ℝ (∞ : ℕ∞ω) η :=
  η.contDiff'

/-- Continuity of a `NormalizedCutoff`. -/
@[continuity, fun_prop]
theorem NormalizedCutoff.continuous (η : NormalizedCutoff) : Continuous η :=
  η.contDiff.continuous

/-- Topological support of a `NormalizedCutoff` lies in `ballOne`. -/
theorem NormalizedCutoff.tsupport_subset (η : NormalizedCutoff) : tsupport η ⊆ ballOne :=
  η.tsupport_subset'

/-- Compact support of a `NormalizedCutoff` on `ℝ³`. -/
theorem NormalizedCutoff.hasCompactSupport (η : NormalizedCutoff) : HasCompactSupport η :=
  (isCompact_closedBall (0 : Vec3) 1).of_isClosed_subset (isClosed_tsupport η)
    (η.tsupport_subset.trans (by rw [ballOne_def]; exact Metric.ball_subset_closedBall))

/-- Uniform pointwise norm bound for a `NormalizedCutoff`. -/
theorem NormalizedCutoff.exists_norm_le (η : NormalizedCutoff) :
    ∃ M ≥ 0, ∀ x, ‖η x‖ ≤ M := by
  obtain ⟨M, hM⟩ := η.continuous.norm.bddAbove_range_of_hasCompactSupport
    (η.hasCompactSupport.comp_left norm_zero)
  refine ⟨max M 0, le_max_right M 0, fun x ↦ ?_⟩
  exact (hM (Set.mem_range_self x)).trans (le_max_left M 0)

/-- Evaluation `η x = 1` on `ballThreeQuarters`. -/
theorem NormalizedCutoff.eq_one_on (η : NormalizedCutoff) {x : Vec3}
    (hx : x ∈ ballThreeQuarters) : η x = 1 :=
  η.eq_one_on' x hx

/-- Evaluation `η x = 1` on the inner pressure observation ball `ballHalf`. -/
theorem NormalizedCutoff.eq_one_on_ballHalf (η : NormalizedCutoff) {x : Vec3}
    (hx : x ∈ ballHalf) : η x = 1 :=
  η.eq_one_on (ballHalf_subset_ballThreeQuarters hx)

/-- Vanishing `1 - η x = 0` on `ballThreeQuarters`. -/
theorem NormalizedCutoff.one_sub_eq_zero_on_ballThreeQuarters (η : NormalizedCutoff) {x : Vec3}
    (hx : x ∈ ballThreeQuarters) : 1 - η x = 0 :=
  sub_eq_zero.mpr (η.eq_one_on hx).symm

/-- Canonical smooth radial cutoff in `NormalizedCutoff` constructed from `ContDiffBump` with
inner radius `3 / 4` and outer radius `7 / 8`. -/
def canonicalNormalizedCutoff : NormalizedCutoff :=
  let b : ContDiffBump (0 : Vec3) := ⟨3 / 4, 7 / 8, by positivity, by norm_num⟩
  { toFun := b
    contDiff' := b.contDiff
    tsupport_subset' := by
      rw [b.tsupport_eq, ballOne_def]
      exact Metric.closedBall_subset_ball (by norm_num)
    eq_one_on' := fun x hx ↦ b.one_of_mem_closedBall
      (Metric.ball_subset_closedBall (by rwa [ballThreeQuarters_def] at hx)) }

/-- Inhabitation of `NormalizedCutoff` via `canonicalNormalizedCutoff`. -/
instance instInhabitedNormalizedCutoff : Inhabited NormalizedCutoff :=
  ⟨canonicalNormalizedCutoff⟩

/-- Nonemptiness of the class of smooth normalized cutoffs `NormalizedCutoff`. -/
theorem nonempty_normalizedCutoff : Nonempty NormalizedCutoff :=
  ⟨canonicalNormalizedCutoff⟩

/-! ### 2. Bochner `L^{3/2}` and `L^3` Spaces and Double Riesz Operator -/

/-- Scale-critical pressure integrability exponent `3 / 2 : ℝ≥0∞`. -/
abbrev expThreeHalves : ℝ≥0∞ := (3 : ℝ≥0∞) / 2

/-- Strict inequality `1 < 3 / 2` in `ℝ≥0∞`. -/
theorem one_lt_expThreeHalves : 1 < expThreeHalves := by
  rw [expThreeHalves, ENNReal.lt_div_iff_mul_lt (Or.inl (by norm_num)) (Or.inl (by norm_num))]
  norm_num

/-- Finiteness `(3 / 2 : ℝ≥0∞) ≠ ∞`. -/
theorem expThreeHalves_ne_top : expThreeHalves ≠ (∞ : ℝ≥0∞) :=
  ENNReal.div_ne_top (by norm_num) (by norm_num)

/-- Scoped Banach-range typeclass instance `1 ≤ 3 / 2`. -/
scoped instance instFactOneLeExpThreeHalves : Fact (1 ≤ expThreeHalves) :=
  ⟨one_lt_expThreeHalves.le⟩

/-- Scoped Banach-range typeclass instance `1 ≤ 3`. -/
scoped instance instFactOneLeThree : Fact (1 ≤ (3 : ℝ≥0∞)) :=
  ⟨by norm_num⟩

/-- Scoped Hölder exponent relation `1 / 3 + 1 / 3 = 1 / (3 / 2)`. -/
scoped instance instHolderTripleThreeThreeThreeHalves :
    ENNReal.HolderTriple 3 3 expThreeHalves where
  inv_add_inv_eq_inv := by
    have hnn : ((3 : ℝ≥0)⁻¹ + (3 : ℝ≥0)⁻¹ : ℝ≥0) = (3 : ℝ≥0)⁻¹ * 2 := by norm_num
    have hcoe := congrArg (fun x : ℝ≥0 ↦ (x : ℝ≥0∞)) hnn
    rw [ENNReal.coe_add, ENNReal.coe_mul, ENNReal.coe_inv (by norm_num : (3 : ℝ≥0) ≠ 0),
      ENNReal.coe_ofNat, ENNReal.coe_ofNat] at hcoe
    rw [hcoe, expThreeHalves, ENNReal.inv_div (Or.inl (by norm_num)) (Or.inl (by norm_num)),
      div_eq_mul_inv, mul_comm]

/-- Pressure observation Bochner space `Y_prs = L^{3/2}(I; L^{3/2}(B_{1/2}))`. -/
abbrev PressureObsSpace : Type :=
  Lp (Lp ℝ expThreeHalves (volume.restrict ballHalf))
    expThreeHalves (volume.restrict unitTimeInterval)

/-- Scalar source entry Bochner space `L^{3/2}(I; L^{3/2}(B_1))`. -/
abbrev SourceEntrySpace : Type :=
  Lp (Lp ℝ expThreeHalves (volume.restrict ballOne))
    expThreeHalves (volume.restrict unitTimeInterval)

/-- Tensor pressure-source space `X_src = L^{3/2}(I; L^{3/2}(B_1))^{3 × 3}`. -/
abbrev SourceTensorSpace : Type := Fin 3 → Fin 3 → SourceEntrySpace

/-- Scalar annular source entry Bochner space `L^{3/2}(I; L^{3/2}(A_{3/4,1}))`. -/
abbrev AnnularEntrySpace : Type :=
  Lp (Lp ℝ expThreeHalves (volume.restrict annulus341))
    expThreeHalves (volume.restrict unitTimeInterval)

/-- Annular tensor source space `L^{3/2}(I; L^{3/2}(A_{3/4,1}))^{3 × 3}`. -/
abbrev AnnularTensorSpace : Type := Fin 3 → Fin 3 → AnnularEntrySpace

/-- Localized velocity Bochner space `L^3(I; L^3(B_1; ℝ³))`. -/
abbrev VelSpaceB1 : Type :=
  Lp (Lp Vec3 3 (volume.restrict ballOne)) 3 (volume.restrict unitTimeInterval)

/-- Annular velocity Bochner space `L^3(I; L^3(A_{3/4,1}; ℝ³))`. -/
abbrev VelSpaceAnnulus : Type :=
  Lp (Lp Vec3 3 (volume.restrict annulus341)) 3 (volume.restrict unitTimeInterval)

private local instance instNontrivialVec3 : Nontrivial Vec3 := by
  refine ⟨0, EuclideanSpace.single 0 (1 : ℝ), fun h ↦ ?_⟩
  have h0 : (0 : Vec3) 0 = (EuclideanSpace.single 0 (1 : ℝ) : Vec3) 0 := congrArg (fun v ↦ v 0) h
  simp at h0

private def realDoubleRieszL2 (i j : Fin 3) :
    Lp ℝ 2 (volume : Measure Vec3) →L[ℝ] Lp ℝ 2 (volume : Measure Vec3) :=
  (Complex.reCLM.compLpL 2 (volume : Measure Vec3)).comp <|
    ((TauCeti.rieszTransform ℂ (EuclideanSpace.single i (1 : ℝ))).restrictScalars ℝ).comp <|
      ((TauCeti.rieszTransform ℂ (EuclideanSpace.single j (1 : ℝ))).restrictScalars ℝ).comp <|
        Complex.ofRealCLM.compLpL 2 (volume : Measure Vec3)

private lemma exists_eLpNorm_realDoubleRieszL2_le (i j : Fin 3) :
    ∃ C : ℝ≥0, ∀ f : Lp ℝ 2 (volume : Measure Vec3),
      MemLp f expThreeHalves (volume : Measure Vec3) →
        eLpNorm (realDoubleRieszL2 i j f) expThreeHalves (volume : Measure Vec3) ≤
          C * eLpNorm f expThreeHalves (volume : Measure Vec3) := by
  obtain ⟨C₀, hC₀⟩ := TauCeti.exists_eLpNorm_rieszTransform_le
    (E := Vec3) (F := ℂ) one_lt_expThreeHalves expThreeHalves_ne_top
  let ei : Vec3 := EuclideanSpace.single i (1 : ℝ)
  let ej : Vec3 := EuclideanSpace.single j (1 : ℝ)
  refine ⟨C₀ * ‖ei‖₊ * (C₀ * ‖ej‖₊), fun f _hf ↦ ?_⟩
  let fC : Lp ℂ 2 (volume : Measure Vec3) :=
    Complex.ofRealCLM.compLpL 2 (volume : Measure Vec3) f
  let g₁ : Lp ℂ 2 (volume : Measure Vec3) := TauCeti.rieszTransform ℂ ej fC
  let g₂ : Lp ℂ 2 (volume : Measure Vec3) := TauCeti.rieszTransform ℂ ei g₁
  have hre : eLpNorm (realDoubleRieszL2 i j f) expThreeHalves (volume : Measure Vec3) ≤
      eLpNorm g₂ expThreeHalves (volume : Measure Vec3) := by
    refine eLpNorm_mono_ae (Lp.aestronglyMeasurable _) ?_
    filter_upwards [Complex.reCLM.coeFn_compLpL g₂] with x hx
    change ‖(Complex.reCLM.compLpL 2 (volume : Measure Vec3) g₂) x‖ ≤ ‖g₂ x‖
    rw [hx]
    simpa [Real.norm_eq_abs] using Complex.abs_re_le_norm (g₂ x)
  have hfC : eLpNorm fC expThreeHalves (volume : Measure Vec3) ≤
      eLpNorm f expThreeHalves (volume : Measure Vec3) := by
    refine eLpNorm_mono_ae (Lp.aestronglyMeasurable _) ?_
    filter_upwards [Complex.ofRealCLM.coeFn_compLpL f] with x hx
    rw [hx]
    simp
  calc eLpNorm (realDoubleRieszL2 i j f) expThreeHalves (volume : Measure Vec3)
      ≤ eLpNorm g₂ expThreeHalves (volume : Measure Vec3) := hre
    _ ≤ C₀ * ‖ei‖₊ * eLpNorm g₁ expThreeHalves (volume : Measure Vec3) := hC₀ ei g₁
    _ ≤ C₀ * ‖ei‖₊ * (C₀ * ‖ej‖₊ * eLpNorm fC expThreeHalves (volume : Measure Vec3)) := by
        gcongr
        exact hC₀ ej fC
    _ ≤ C₀ * ‖ei‖₊ * (C₀ * ‖ej‖₊ * eLpNorm f expThreeHalves (volume : Measure Vec3)) := by
        gcongr
    _ = ((C₀ * ‖ei‖₊ * (C₀ * ‖ej‖₊) : ℝ≥0) : ℝ≥0∞) *
          eLpNorm f expThreeHalves (volume : Measure Vec3) := by
        push_cast
        ring

/-- Whole-space real double Riesz transform `R_i R_j` on `L^{3/2}(ℝ³)`, constructed as the
unique `L^{3/2}` strong-type extension of the real `L²` double Riesz multiplier. -/
def realDoubleRieszLp32 (i j : Fin 3) :
    Lp ℝ expThreeHalves (volume : Measure Vec3) →L[ℝ]
      Lp ℝ expThreeHalves (volume : Measure Vec3) :=
  let h := exists_eLpNorm_realDoubleRieszL2_le i j
  (realDoubleRieszL2 i j).strongTypeExtension h.choose h.choose_spec expThreeHalves_ne_top

private def restrictUnivToVolumeCLM :
    Lp ℝ expThreeHalves ((volume : Measure Vec3).restrict Set.univ) →L[ℝ]
      Lp ℝ expThreeHalves (volume : Measure Vec3) :=
  Lp.LpToLpOfMeasureLeSMul (by simp : (1 : ℝ≥0∞) ≠ (∞ : ℝ≥0∞))
    (by rw [one_smul, Measure.restrict_univ])

private def spatialRieszEntryCLM (i j : Fin 3) :
    Lp ℝ expThreeHalves (volume.restrict ballOne) →L[ℝ]
      Lp ℝ expThreeHalves (volume.restrict ballHalf) :=
  (LpToLpRestrictCLM Vec3 ℝ ℝ (volume : Measure Vec3) expThreeHalves ballHalf).comp <|
    (realDoubleRieszLp32 i j).comp <|
      restrictUnivToVolumeCLM.comp
        (TauCeti.extendByZeroLpₗᵢ ℝ (volume : Measure Vec3)
          measurableSet_ballOne.nullMeasurableSet (Set.subset_univ ballOne)).toContinuousLinearMap

private def tensorEntryProjCLM (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (i j : Fin 3) : (Fin 3 → Fin 3 → E) →L[ℝ] E :=
  LinearMap.mkContinuous
    { toFun := fun F ↦ F i j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1
    fun F ↦ by
      rw [one_mul]
      exact (norm_le_pi_norm (F i) j).trans (norm_le_pi_norm F i)

/-- Localized pressure-source double Riesz operator
`F ↦ ∑_{i, j} (R_i R_j (ext_0 F_{ij}))|_{B_{1/2}}` from `SourceTensorSpace` to `PressureObsSpace`,
applied slicewise in time. -/
def rieszPressureCLM : SourceTensorSpace →L[ℝ] PressureObsSpace :=
  ∑ i : Fin 3, ∑ j : Fin 3,
    ((spatialRieszEntryCLM i j).compLpL expThreeHalves (volume.restrict unitTimeInterval)).comp
      (tensorEntryProjCLM SourceEntrySpace i j)

/-- Operator norm constant `C_Riesz = ‖rieszPressureCLM‖` of the localized double Riesz pressure
operator at exponent `3 / 2`. -/
def rieszBoundConst : ℝ := ‖rieszPressureCLM‖

/-- Unfolding identity for `rieszBoundConst`. -/
theorem rieszBoundConst_def : rieszBoundConst = ‖rieszPressureCLM‖ := by rfl

/-- Nonnegativity of `rieszBoundConst`. -/
theorem rieszBoundConst_nonneg : 0 ≤ rieszBoundConst := by
  rw [rieszBoundConst_def]; exact norm_nonneg rieszPressureCLM

/-- Calderón-Zygmund `L^{3/2}` bound `‖rieszPressureCLM F‖ ≤ rieszBoundConst * ‖F‖`. -/
theorem norm_rieszPressureCLM_apply_le (F : SourceTensorSpace) :
    ‖rieszPressureCLM F‖ ≤ rieszBoundConst * ‖F‖ := by
  rw [rieszBoundConst_def]; exact rieszPressureCLM.le_opNorm F

/-! ### 3. Concrete Pressure-Source Mismatch, Decomposition, and Core Bounds -/

private def vec3OuterEntryLinear (i j : Fin 3) : Vec3 →ₗ[ℝ] Vec3 →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun u v ↦ u i * v j)
    (fun u₁ u₂ v ↦ by simp [add_mul])
    (fun c u v ↦ by simp [mul_assoc])
    (fun u v₁ v₂ ↦ by simp [mul_add])
    (fun c u v ↦ by simp [mul_left_comm])

private def vec3OuterEntryCLM (i j : Fin 3) : Vec3 →L[ℝ] Vec3 →L[ℝ] ℝ :=
  (vec3OuterEntryLinear i j).mkContinuous₂ 1 fun u v ↦ by
    simp only [vec3OuterEntryLinear, LinearMap.mk₂_apply, Real.norm_eq_abs, abs_mul, one_mul]
    exact mul_le_mul (PiLp.norm_apply_le u i) (PiLp.norm_apply_le v j)
      (abs_nonneg _) (norm_nonneg u)

private lemma norm_vec3OuterEntryCLM_le (i j : Fin 3) :
    ‖vec3OuterEntryCLM i j‖ ≤ 1 :=
  LinearMap.mkContinuous₂_norm_le (vec3OuterEntryLinear i j) zero_le_one _

private def bochnerOuterEntryCLM (μ : Measure Vec3) (i j : Fin 3) :
    Lp (Lp Vec3 3 μ) 3 (volume.restrict unitTimeInterval) →L[ℝ]
      Lp (Lp Vec3 3 μ) 3 (volume.restrict unitTimeInterval) →L[ℝ]
        Lp (Lp ℝ expThreeHalves μ) expThreeHalves (volume.restrict unitTimeInterval) :=
  ((vec3OuterEntryCLM i j).holderL μ 3 3 expThreeHalves).holderL
    (volume.restrict unitTimeInterval) 3 3 expThreeHalves

private lemma norm_bochnerOuterEntryCLM_le (μ : Measure Vec3) (i j : Fin 3) :
    ‖bochnerOuterEntryCLM μ i j‖ ≤ 1 :=
  (ContinuousLinearMap.norm_holderL_le _).trans <|
    (ContinuousLinearMap.norm_holderL_le _).trans (norm_vec3OuterEntryCLM_le i j)

/-- Quadratic velocity source tensor `f_{ij} = u_i u_j` in `SourceTensorSpace` constructed via
iterated spatial and temporal Hölder bilinear pairings at `(3, 3, 3 / 2)`. -/
def quadVelTensor (u : VelSpaceB1) : SourceTensorSpace :=
  fun i j ↦ bochnerOuterEntryCLM (volume.restrict ballOne) i j u u

@[simp]
theorem quadVelTensor_zero : quadVelTensor 0 = 0 := by
  ext i j : 2
  simp [quadVelTensor]

/-- Quadratic scaling of `quadVelTensor` under scalar multiplication. -/
theorem quadVelTensor_smul (c : ℝ) (u : VelSpaceB1) :
    quadVelTensor (c • u) = (c ^ 2) • quadVelTensor u := by
  ext i j : 2
  simp [quadVelTensor, sq, mul_smul]

private def quadVelTensorAnnulus (w : VelSpaceAnnulus) : AnnularTensorSpace :=
  fun i j ↦ bochnerOuterEntryCLM (volume.restrict annulus341) i j w w

private lemma norm_quadVelTensorAnnulus_le (w : VelSpaceAnnulus) :
    ‖quadVelTensorAnnulus w‖ ≤ ‖w‖ ^ 2 := by
  refine (pi_norm_le_iff_of_nonneg (sq_nonneg ‖w‖)).mpr fun i ↦ ?_
  refine (pi_norm_le_iff_of_nonneg (sq_nonneg ‖w‖)).mpr fun j ↦ ?_
  calc ‖quadVelTensorAnnulus w i j‖
      = ‖bochnerOuterEntryCLM (volume.restrict annulus341) i j w w‖ := rfl
    _ ≤ ‖bochnerOuterEntryCLM (volume.restrict annulus341) i j‖ * ‖w‖ * ‖w‖ :=
        ContinuousLinearMap.le_opNorm₂ _ w w
    _ ≤ 1 * ‖w‖ * ‖w‖ := by
        gcongr
        exact norm_bochnerOuterEntryCLM_le (volume.restrict annulus341) i j
    _ = ‖w‖ ^ 2 := by ring

/-- Clean finite-window source tensor `F^{\mathrm{cl}}_{ij} = U_i U_j + R_{ij}`. -/
def cleanSourceTensor (U : VelSpaceB1) (R : SourceTensorSpace) : SourceTensorSpace :=
  quadVelTensor U + R

/-- Unfolding identity for `cleanSourceTensor`. -/
theorem cleanSourceTensor_def (U : VelSpaceB1) (R : SourceTensorSpace) :
    cleanSourceTensor U R = quadVelTensor U + R := by rfl

@[simp]
theorem cleanSourceTensor_zero : cleanSourceTensor 0 0 = 0 := by
  simp [cleanSourceTensor]

private lemma memLp_top_of_continuous_norm_le {φ : Vec3 → ℝ} (hcont : Continuous φ)
    {M : ℝ} (hM : ∀ x, ‖φ x‖ ≤ M) (μ : Measure Vec3) :
    MemLp φ (∞ : ℝ≥0∞) μ :=
  memLp_top_of_bound hcont.aestronglyMeasurable M (Filter.Eventually.of_forall hM)

private def mulBoundedScalarSpatialCLM (φ : Vec3 → ℝ) (hcont : Continuous φ)
    (hbound : ∃ M ≥ 0, ∀ x, ‖φ x‖ ≤ M) (μ : Measure Vec3) :
    Lp ℝ expThreeHalves μ →L[ℝ] Lp ℝ expThreeHalves μ :=
  let φLp : Lp ℝ (∞ : ℝ≥0∞) μ :=
    (memLp_top_of_continuous_norm_le hcont hbound.choose_spec.2 μ).toLp φ
  (ContinuousLinearMap.mul ℝ ℝ).holderL μ (∞ : ℝ≥0∞) expThreeHalves expThreeHalves φLp

private lemma coeFn_mulBoundedScalarSpatialCLM (φ : Vec3 → ℝ) (hcont : Continuous φ)
    (hbound : ∃ M ≥ 0, ∀ x, ‖φ x‖ ≤ M) (μ : Measure Vec3) (g : Lp ℝ expThreeHalves μ) :
    mulBoundedScalarSpatialCLM φ hcont hbound μ g =ᵐ[μ] fun x ↦ φ x * g x := by
  let hmem := memLp_top_of_continuous_norm_le hcont hbound.choose_spec.2 μ
  filter_upwards [
    (ContinuousLinearMap.mul ℝ ℝ).coeFn_holder (r := expThreeHalves) (hmem.toLp φ) g,
    hmem.coeFn_toLp] with x hx₁ hx₂
  simpa [mulBoundedScalarSpatialCLM, hx₂] using hx₁

private lemma exists_norm_one_sub_cutoff_le (η : NormalizedCutoff) :
    ∃ M ≥ 0, ∀ x, ‖1 - η x‖ ≤ M := by
  obtain ⟨M, hM₀, hM⟩ := η.exists_norm_le
  refine ⟨1 + M, by positivity, fun x ↦ ?_⟩
  calc ‖1 - η x‖ ≤ ‖(1 : ℝ)‖ + ‖η x‖ := norm_sub_le 1 (η x)
    _ ≤ 1 + M := by simpa using hM x

private def mulCutoffEntryCLM (η : NormalizedCutoff) :
    SourceEntrySpace →L[ℝ] SourceEntrySpace :=
  (mulBoundedScalarSpatialCLM η η.continuous η.exists_norm_le
    (volume.restrict ballOne)).compLpL expThreeHalves (volume.restrict unitTimeInterval)

/-- Pointwise multiplication `f ↦ η f` on `SourceTensorSpace`. -/
def mulCutoffSource (η : NormalizedCutoff) : SourceTensorSpace →L[ℝ] SourceTensorSpace :=
  ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.pi fun j ↦
    (mulCutoffEntryCLM η).comp (tensorEntryProjCLM SourceEntrySpace i j)

private def spatialRestrictEntryAnnulus :
    Lp ℝ expThreeHalves (volume.restrict ballOne) →L[ℝ]
      Lp ℝ expThreeHalves (volume.restrict annulus341) :=
  Lp.LpToLpOfMeasureLeSMul (by simp : (1 : ℝ≥0∞) ≠ (∞ : ℝ≥0∞))
    (by simpa only [one_smul] using Measure.restrict_mono annulus341_subset_ballOne le_rfl)

private def restrictSourceEntryAnnulus : SourceEntrySpace →L[ℝ] AnnularEntrySpace :=
  spatialRestrictEntryAnnulus.compLpL expThreeHalves (volume.restrict unitTimeInterval)

private def mulOneSubCutoffOnAnnularEntry (η : NormalizedCutoff) :
    AnnularEntrySpace →L[ℝ] AnnularEntrySpace :=
  (mulBoundedScalarSpatialCLM (fun x ↦ 1 - η x) (continuous_const.sub η.continuous)
    (exists_norm_one_sub_cutoff_le η) (volume.restrict annulus341)).compLpL
    expThreeHalves (volume.restrict unitTimeInterval)

private def mulOneSubCutoffOnAnnular (η : NormalizedCutoff) :
    AnnularTensorSpace →L[ℝ] AnnularTensorSpace :=
  ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.pi fun j ↦
    (mulOneSubCutoffOnAnnularEntry η).comp (tensorEntryProjCLM AnnularEntrySpace i j)

/-- Annular complementary-cutoff multiplication `f ↦ ((1 - η) f)|_{A_{3/4,1}}` from
`SourceTensorSpace` to `AnnularTensorSpace`. -/
def mulOneSubCutoffAnnular (η : NormalizedCutoff) :
    SourceTensorSpace →L[ℝ] AnnularTensorSpace :=
  ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.pi fun j ↦
    ((mulOneSubCutoffOnAnnularEntry η).comp restrictSourceEntryAnnulus).comp
      (tensorEntryProjCLM SourceEntrySpace i j)

/-- Pointwise multiplication `p ↦ η|_{B_{1/2}} p` on `PressureObsSpace`. -/
def mulCutoffPressure (η : NormalizedCutoff) : PressureObsSpace →L[ℝ] PressureObsSpace :=
  (mulBoundedScalarSpatialCLM η η.continuous η.exists_norm_le
    (volume.restrict ballHalf)).compLpL expThreeHalves (volume.restrict unitTimeInterval)

/-- Since `η ≡ 1` on `B_{3/4} ⊇ B_{1/2}`, cutoff multiplication on `PressureObsSpace` is the
identity operator. -/
theorem mulCutoffPressure_eq_id (η : NormalizedCutoff) :
    mulCutoffPressure η = ContinuousLinearMap.id ℝ PressureObsSpace := by
  have hspatial : mulBoundedScalarSpatialCLM η η.continuous η.exists_norm_le
      (volume.restrict ballHalf) =
      ContinuousLinearMap.id ℝ (Lp ℝ expThreeHalves (volume.restrict ballHalf)) := by
    ext g : 1
    refine Lp.ext ?_
    filter_upwards [coeFn_mulBoundedScalarSpatialCLM η η.continuous η.exists_norm_le
      (volume.restrict ballHalf) g, ae_restrict_mem measurableSet_ballHalf] with x hx hmem
    rw [hx, η.eq_one_on_ballHalf hmem, one_mul, ContinuousLinearMap.id_apply]
  ext p : 1
  refine Lp.ext ?_
  filter_upwards [(mulBoundedScalarSpatialCLM η η.continuous η.exists_norm_le
    (volume.restrict ballHalf)).coeFn_compLpL p] with t ht
  change (mulCutoffPressure η p) t = p t
  change ((mulBoundedScalarSpatialCLM η η.continuous η.exists_norm_le
    (volume.restrict ballHalf)).compLpL expThreeHalves
    (volume.restrict unitTimeInterval) p) t = p t
  rw [ht, hspatial, ContinuousLinearMap.id_apply]

@[simp]
theorem mulCutoffPressure_apply (η : NormalizedCutoff) (p : PressureObsSpace) :
    mulCutoffPressure η p = p := by
  rw [mulCutoffPressure_eq_id, ContinuousLinearMap.id_apply]

private def spatialRestrictVelAnnulus :
    Lp Vec3 3 (volume.restrict ballOne) →L[ℝ] Lp Vec3 3 (volume.restrict annulus341) :=
  Lp.LpToLpOfMeasureLeSMul (by simp : (1 : ℝ≥0∞) ≠ (∞ : ℝ≥0∞))
    (by simpa only [one_smul] using Measure.restrict_mono annulus341_subset_ballOne le_rfl)

/-- Spatial restriction `u ↦ u|_{A_{3/4,1}}` from `VelSpaceB1` to `VelSpaceAnnulus`. -/
def restrictVelAnnulus : VelSpaceB1 →L[ℝ] VelSpaceAnnulus :=
  spatialRestrictVelAnnulus.compLpL 3 (volume.restrict unitTimeInterval)

/-- Active localized pressure map `f ↦ R_i R_j (η f_{ij})` from `SourceTensorSpace` to
`PressureObsSpace`. -/
def activeLocalizedPressure (η : NormalizedCutoff) :
    SourceTensorSpace →L[ℝ] PressureObsSpace :=
  rieszPressureCLM.comp (mulCutoffSource η)

/-- Evaluation identity for `activeLocalizedPressure`. -/
theorem activeLocalizedPressure_apply (η : NormalizedCutoff) (f : SourceTensorSpace) :
    activeLocalizedPressure η f = rieszPressureCLM (mulCutoffSource η f) := by rfl

/-- Clean active pressure map
`F^{\mathrm{cl}} ↦ P_{\mathrm{prs}}^{\mathrm{cl}} R_i R_j(F^{\mathrm{cl}}_{ij})`. -/
def cleanActivePressure (Pcl : PressureObsSpace →L[ℝ] PressureObsSpace) :
    SourceTensorSpace →L[ℝ] PressureObsSpace :=
  Pcl.comp rieszPressureCLM

/-- Evaluation identity for `cleanActivePressure`. -/
theorem cleanActivePressure_apply (Pcl : PressureObsSpace →L[ℝ] PressureObsSpace)
    (Fcl : SourceTensorSpace) :
    cleanActivePressure Pcl Fcl = Pcl (rieszPressureCLM Fcl) := by rfl

/-- Concrete pressure-source mismatch `p^{\mathrm{act}} - p^{\mathrm{cl}} - h^{\mathrm{harm}}` in
`PressureObsSpace`. -/
def concretePressureMismatch (η : NormalizedCutoff)
    (Pcl : PressureObsSpace →L[ℝ] PressureObsSpace)
    (f Fcl : SourceTensorSpace) (hharm : PressureObsSpace) : PressureObsSpace :=
  activeLocalizedPressure η f - cleanActivePressure Pcl Fcl - hharm

/-- Unfolding identity for `concretePressureMismatch`. -/
theorem concretePressureMismatch_def (η : NormalizedCutoff)
    (Pcl : PressureObsSpace →L[ℝ] PressureObsSpace)
    (f Fcl : SourceTensorSpace) (hharm : PressureObsSpace) :
    concretePressureMismatch η Pcl f Fcl hharm =
      activeLocalizedPressure η f - cleanActivePressure Pcl Fcl - hharm := by rfl

/-- Concrete pressure-source error norm `‖concretePressureMismatch η Pcl f Fcl hharm‖` in
`Y_{\mathrm{prs}}`. -/
def concretePressureErr (η : NormalizedCutoff)
    (Pcl : PressureObsSpace →L[ℝ] PressureObsSpace)
    (f Fcl : SourceTensorSpace) (hharm : PressureObsSpace) : ℝ :=
  ‖concretePressureMismatch η Pcl f Fcl hharm‖

/-- Unfolding identity for `concretePressureErr`. -/
theorem concretePressureErr_def (η : NormalizedCutoff)
    (Pcl : PressureObsSpace →L[ℝ] PressureObsSpace)
    (f Fcl : SourceTensorSpace) (hharm : PressureObsSpace) :
    concretePressureErr η Pcl f Fcl hharm =
      ‖concretePressureMismatch η Pcl f Fcl hharm‖ := by rfl

/-- Nonnegativity of `concretePressureErr`. -/
theorem concretePressureErr_nonneg (η : NormalizedCutoff)
    (Pcl : PressureObsSpace →L[ℝ] PressureObsSpace)
    (f Fcl : SourceTensorSpace) (hharm : PressureObsSpace) :
    0 ≤ concretePressureErr η Pcl f Fcl hharm := by
  rw [concretePressureErr_def]; exact norm_nonneg _

/-- Cutoff-Riesz commutator `C_η(f) = R_i R_j(η f_{ij}) - η R_i R_j(f_{ij})` as a continuous
linear operator from `SourceTensorSpace` to `PressureObsSpace`. -/
def cutoffCommutator (η : NormalizedCutoff) : SourceTensorSpace →L[ℝ] PressureObsSpace :=
  rieszPressureCLM.comp (mulCutoffSource η) - (mulCutoffPressure η).comp rieszPressureCLM

/-- Evaluation identity for `cutoffCommutator`. -/
theorem cutoffCommutator_apply (η : NormalizedCutoff) (f : SourceTensorSpace) :
    cutoffCommutator η f =
      rieszPressureCLM (mulCutoffSource η f) - mulCutoffPressure η (rieszPressureCLM f) := by rfl

/-- Active source residual
`E_{\mathrm{act}}^{\mathrm{src}} = η R_i R_j(f_{ij}) - R_i R_j(F^{\mathrm{cl}}_{ij})`. -/
def activeSourceResidual (η : NormalizedCutoff) (f Fcl : SourceTensorSpace) :
    PressureObsSpace :=
  mulCutoffPressure η (rieszPressureCLM f) - rieszPressureCLM Fcl

/-- Unfolding identity for `activeSourceResidual`. -/
theorem activeSourceResidual_def (η : NormalizedCutoff) (f Fcl : SourceTensorSpace) :
    activeSourceResidual η f Fcl =
      mulCutoffPressure η (rieszPressureCLM f) - rieszPressureCLM Fcl := by rfl

/-- Clean pressure-projection residual tail
`E_{\mathrm{proj}}^{\mathrm{cl}} = (I - P_{\mathrm{prs}}^{\mathrm{cl}}) R_i R_j(F_{ij})`. -/
def cleanProjResidual (Pcl : PressureObsSpace →L[ℝ] PressureObsSpace) :
    SourceTensorSpace →L[ℝ] PressureObsSpace :=
  (ContinuousLinearMap.id ℝ PressureObsSpace - Pcl).comp rieszPressureCLM

/-- Evaluation identity for `cleanProjResidual`. -/
theorem cleanProjResidual_apply (Pcl : PressureObsSpace →L[ℝ] PressureObsSpace)
    (Fcl : SourceTensorSpace) :
    cleanProjResidual Pcl Fcl =
      rieszPressureCLM Fcl - Pcl (rieszPressureCLM Fcl) := by rfl

/-- Harmonic gauge residual `E_{\mathrm{harm}} = -h^{\mathrm{harm}}` under the direct-observation
convention `h^{\mathrm{harm}} ∈ Y_{\mathrm{prs}}`. -/
def harmResidualDirect (hharm : PressureObsSpace) : PressureObsSpace :=
  -hharm

/-- Unfolding identity for `harmResidualDirect`. -/
theorem harmResidualDirect_def (hharm : PressureObsSpace) :
    harmResidualDirect hharm = -hharm := by rfl

/-- Retained harmonic tail `h_{\mathrm{harm}} = (I - Π_{\mathrm{harm}}) p_{\mathrm{harm}}` in an
abstract harmonic pressure space `Yharm`. -/
def retainedHarmonicTail {Yharm : Type*} [NormedAddCommGroup Yharm] [NormedSpace ℝ Yharm]
    (Piharm : Yharm →L[ℝ] Yharm) (pharm : Yharm) : Yharm :=
  (ContinuousLinearMap.id ℝ Yharm - Piharm) pharm

/-- Unfolding identity for `retainedHarmonicTail`. -/
theorem retainedHarmonicTail_def {Yharm : Type*} [NormedAddCommGroup Yharm]
    [NormedSpace ℝ Yharm] (Piharm : Yharm →L[ℝ] Yharm) (pharm : Yharm) :
    retainedHarmonicTail Piharm pharm = (ContinuousLinearMap.id ℝ Yharm - Piharm) pharm := by rfl

/-- Harmonic gauge residual
`E_{\mathrm{harm}} = -J_{\mathrm{harm}}(I - Π_{\mathrm{harm}}) p_{\mathrm{harm}}`
under the observation-map convention. -/
def harmResidualObs {Yharm : Type*} [NormedAddCommGroup Yharm] [NormedSpace ℝ Yharm]
    (Jharm : Yharm →L[ℝ] PressureObsSpace) (Piharm : Yharm →L[ℝ] Yharm)
    (pharm : Yharm) : PressureObsSpace :=
  -Jharm (retainedHarmonicTail Piharm pharm)

/-- Unfolding identity for `harmResidualObs`. -/
theorem harmResidualObs_def {Yharm : Type*} [NormedAddCommGroup Yharm] [NormedSpace ℝ Yharm]
    (Jharm : Yharm →L[ℝ] PressureObsSpace) (Piharm : Yharm →L[ℝ] Yharm)
    (pharm : Yharm) :
    harmResidualObs Jharm Piharm pharm = -Jharm (retainedHarmonicTail Piharm pharm) := by rfl

/-- Active source covariance mismatch `M^{\mathrm{act}}_{ij} = η f_{ij} - F^{\mathrm{cl}}_{ij}` in
`SourceTensorSpace`. -/
def activeSourceMismatch (η : NormalizedCutoff) (f Fcl : SourceTensorSpace) :
    SourceTensorSpace :=
  mulCutoffSource η f - Fcl

/-- Unfolding identity for `activeSourceMismatch`. -/
theorem activeSourceMismatch_def (η : NormalizedCutoff) (f Fcl : SourceTensorSpace) :
    activeSourceMismatch η f Fcl = mulCutoffSource η f - Fcl := by rfl

/-- Four-part algebraic decomposition of the concrete pressure-source mismatch into cutoff
commutator, active source residual, clean projection tail, and harmonic gauge residual. -/
theorem concretePressureMismatch_eq_sum (η : NormalizedCutoff)
    (Pcl : PressureObsSpace →L[ℝ] PressureObsSpace)
    (f Fcl : SourceTensorSpace) (hharm : PressureObsSpace) :
    concretePressureMismatch η Pcl f Fcl hharm =
      cutoffCommutator η f + activeSourceResidual η f Fcl +
        cleanProjResidual Pcl Fcl + harmResidualDirect hharm := by
  simp only [concretePressureMismatch_def, activeLocalizedPressure_apply,
    cleanActivePressure_apply, cutoffCommutator_apply, activeSourceResidual_def,
    cleanProjResidual_apply, harmResidualDirect_def]
  abel

/-- Triangle-inequality bound on `concretePressureErr` by the sum of the norms of its four
decomposition components. -/
theorem concretePressureErr_le_sum (η : NormalizedCutoff)
    (Pcl : PressureObsSpace →L[ℝ] PressureObsSpace)
    (f Fcl : SourceTensorSpace) (hharm : PressureObsSpace) :
    concretePressureErr η Pcl f Fcl hharm ≤
      ‖cutoffCommutator η f‖ + ‖activeSourceResidual η f Fcl‖ +
        ‖cleanProjResidual Pcl Fcl‖ + ‖harmResidualDirect hharm‖ := by
  rw [concretePressureErr_def, concretePressureMismatch_eq_sum]
  calc ‖cutoffCommutator η f + activeSourceResidual η f Fcl +
          cleanProjResidual Pcl Fcl + harmResidualDirect hharm‖
      ≤ ‖cutoffCommutator η f + activeSourceResidual η f Fcl +
          cleanProjResidual Pcl Fcl‖ + ‖harmResidualDirect hharm‖ := norm_add_le _ _
    _ ≤ ‖cutoffCommutator η f + activeSourceResidual η f Fcl‖ +
          ‖cleanProjResidual Pcl Fcl‖ + ‖harmResidualDirect hharm‖ := by
        gcongr
        exact norm_add_le _ _
    _ ≤ ‖cutoffCommutator η f‖ + ‖activeSourceResidual η f Fcl‖ +
          ‖cleanProjResidual Pcl Fcl‖ + ‖harmResidualDirect hharm‖ := by
        gcongr
        exact norm_add_le _ _

private def extendAnnularEntryCLM : AnnularEntrySpace →L[ℝ] SourceEntrySpace :=
  (TauCeti.extendByZeroLpₗᵢ ℝ (volume : Measure Vec3)
    measurableSet_annulus341.nullMeasurableSet
    annulus341_subset_ballOne).toContinuousLinearMap.compLpL
    expThreeHalves (volume.restrict unitTimeInterval)

private def extendAnnularTensorCLM : AnnularTensorSpace →L[ℝ] SourceTensorSpace :=
  ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.pi fun j ↦
    extendAnnularEntryCLM.comp (tensorEntryProjCLM AnnularEntrySpace i j)

private lemma clm_map_sub {E F : Type*} [TopologicalSpace E] [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace F] [AddCommGroup F] [Module ℝ F] (L : E →L[ℝ] F) (a b : E) :
    L (a - b) = L a - L b :=
  L.toLinearMap.map_sub a b

private lemma extendAnnularTensorCLM_mulOneSubCutoffAnnular (η : NormalizedCutoff)
    (f : SourceTensorSpace) :
    extendAnnularTensorCLM (mulOneSubCutoffAnnular η f) = f - mulCutoffSource η f := by
  ext i j : 2
  let eExt : Lp ℝ expThreeHalves (volume.restrict annulus341) →L[ℝ]
      Lp ℝ expThreeHalves (volume.restrict ballOne) :=
    (TauCeti.extendByZeroLpₗᵢ ℝ (volume : Measure Vec3)
      measurableSet_annulus341.nullMeasurableSet annulus341_subset_ballOne).toContinuousLinearMap
  let mOneSub := mulBoundedScalarSpatialCLM (fun x ↦ 1 - η x) (continuous_const.sub η.continuous)
    (exists_norm_one_sub_cutoff_le η) (volume.restrict annulus341)
  let mEta := mulBoundedScalarSpatialCLM η η.continuous η.exists_norm_le
    (volume.restrict ballOne)
  let rEntry : AnnularEntrySpace := restrictSourceEntryAnnulus (f i j)
  let mEntry : AnnularEntrySpace := mulOneSubCutoffOnAnnularEntry η rEntry
  let cEntry : SourceEntrySpace := mulCutoffEntryCLM η (f i j)
  have hlhs : (extendAnnularTensorCLM (mulOneSubCutoffAnnular η f)) i j =
      extendAnnularEntryCLM mEntry := rfl
  have hrhs : (f - mulCutoffSource η f) i j = f i j - cEntry := rfl
  rw [hlhs, hrhs]
  have hext_eq : extendAnnularEntryCLM mEntry =
      eExt.compLpL expThreeHalves (volume.restrict unitTimeInterval) mEntry := rfl
  have hm_eq : mEntry =
      mOneSub.compLpL expThreeHalves (volume.restrict unitTimeInterval) rEntry := rfl
  have hr_eq : rEntry =
      spatialRestrictEntryAnnulus.compLpL expThreeHalves
        (volume.restrict unitTimeInterval) (f i j) := rfl
  have hc_eq : cEntry =
      mEta.compLpL expThreeHalves (volume.restrict unitTimeInterval) (f i j) := rfl
  refine Lp.ext ?_
  have h1 : ∀ᵐ t ∂(volume.restrict unitTimeInterval),
      (extendAnnularEntryCLM mEntry) t = eExt (mEntry t) := by
    rw [hext_eq]; exact eExt.coeFn_compLpL mEntry
  have h2 : ∀ᵐ t ∂(volume.restrict unitTimeInterval),
      mEntry t = mOneSub (rEntry t) := by
    rw [hm_eq]; exact mOneSub.coeFn_compLpL rEntry
  have h3 : ∀ᵐ t ∂(volume.restrict unitTimeInterval),
      rEntry t = spatialRestrictEntryAnnulus (f i j t) := by
    rw [hr_eq]; exact spatialRestrictEntryAnnulus.coeFn_compLpL (f i j)
  have h4 := Lp.coeFn_sub (f i j) cEntry
  have h5 : ∀ᵐ t ∂(volume.restrict unitTimeInterval),
      cEntry t = mEta (f i j t) := by
    rw [hc_eq]; exact mEta.coeFn_compLpL (f i j)
  filter_upwards [h1, h2, h3, h4, h5] with t ht₁ ht₂ ht₃ ht₄ ht₅
  have h_lhs_t : (extendAnnularEntryCLM mEntry) t =
      eExt (mOneSub (spatialRestrictEntryAnnulus (f i j t))) :=
    ht₁.trans (congrArg eExt (ht₂.trans (congrArg mOneSub ht₃)))
  have h_rhs_t : (f i j - cEntry) t = f i j t - mEta (f i j t) := by
    rw [ht₄, Pi.sub_apply, ht₅]
  rw [h_lhs_t, h_rhs_t]
  let g := f i j t
  let h : Vec3 → ℝ := ballOne.indicator fun x ↦ (1 - η x) * g x
  have hsupp : Function.support h ⊆ annulus341 := by
    intro x hx
    rw [Function.mem_support] at hx
    by_cases hx1 : x ∈ ballOne
    · rw [annulus341_def]
      refine ⟨hx1, fun hx34 ↦ hx ?_⟩
      simp [h, Set.indicator_of_mem hx1, η.one_sub_eq_zero_on_ballThreeQuarters hx34]
    · exact absurd (by simp [h, Set.indicator_of_notMem hx1] : h x = 0) hx
  exact TauCeti.extendByZeroLpₗᵢ_eq_of_ae_eq ℝ measurableSet_annulus341.nullMeasurableSet
    annulus341_subset_ballOne hsupp
    (by
      have hae_res : spatialRestrictEntryAnnulus g =ᵐ[volume.restrict annulus341] g :=
        Lp.coeFn_LpToLpOfMeasureLeSMul _ _ g
      filter_upwards [coeFn_mulBoundedScalarSpatialCLM (fun x ↦ 1 - η x)
        (continuous_const.sub η.continuous) (exists_norm_one_sub_cutoff_le η)
        (volume.restrict annulus341) (spatialRestrictEntryAnnulus g),
        hae_res,
        ae_restrict_mem measurableSet_annulus341] with x hx₁ hx₂ hxA
      rw [hx₁, hx₂]
      simp [h, Set.indicator_of_mem (annulus341_subset_ballOne hxA)])
    (by
      filter_upwards [Lp.coeFn_sub g (mEta g),
        coeFn_mulBoundedScalarSpatialCLM η η.continuous η.exists_norm_le
          (volume.restrict ballOne) g,
        ae_restrict_mem measurableSet_ballOne] with x hx₁ hx₂ hxB
      rw [hx₁, Pi.sub_apply, hx₂]
      simp [h, Set.indicator_of_mem hxB, sub_mul, one_mul])

/-- Fixed-geometry operator constant `C_η` controlling `cutoffCommutator η` on the separated
cutoff annulus `A_{3/4,1}`. -/
def fixedGeomCommutatorConst (η : NormalizedCutoff) : ℝ :=
  ‖(mulCutoffPressure η).comp (rieszPressureCLM.comp extendAnnularTensorCLM)‖

/-- Nonnegativity of `fixedGeomCommutatorConst η`. -/
theorem fixedGeomCommutatorConst_nonneg (η : NormalizedCutoff) :
    0 ≤ fixedGeomCommutatorConst η :=
  norm_nonneg _

/-- Fixed-geometry commutator estimate: `‖C_η(f)‖_{Y_{\mathrm{prs}}}` is bounded by
`fixedGeomCommutatorConst η` times the annular `L^{3/2}` norm of `(1 - η) f`. -/
theorem norm_cutoffCommutator_le (η : NormalizedCutoff) (f : SourceTensorSpace) :
    ‖cutoffCommutator η f‖ ≤
      fixedGeomCommutatorConst η * ‖mulOneSubCutoffAnnular η f‖ := by
  let T : AnnularTensorSpace →L[ℝ] PressureObsSpace :=
    (mulCutoffPressure η).comp (rieszPressureCLM.comp extendAnnularTensorCLM)
  have hcomm : cutoffCommutator η f = -T (mulOneSubCutoffAnnular η f) := by
    have hext := extendAnnularTensorCLM_mulOneSubCutoffAnnular η f
    have hT1 : T (mulOneSubCutoffAnnular η f) =
        mulCutoffPressure η (rieszPressureCLM (f - mulCutoffSource η f)) :=
      congrArg (fun z ↦ mulCutoffPressure η (rieszPressureCLM z)) hext
    have hT : T (mulOneSubCutoffAnnular η f) =
        rieszPressureCLM f - rieszPressureCLM (mulCutoffSource η f) :=
      hT1.trans <| (mulCutoffPressure_apply η _).trans
        (clm_map_sub rieszPressureCLM f (mulCutoffSource η f))
    exact (cutoffCommutator_apply η f).trans <|
      (congrArg (rieszPressureCLM (mulCutoffSource η f) - ·)
        (mulCutoffPressure_apply η (rieszPressureCLM f))).trans <|
        (neg_sub _ _).symm.trans (congrArg Neg.neg hT.symm)
  rw [hcomm, norm_neg]
  exact T.le_opNorm (mulOneSubCutoffAnnular η f)

private lemma restrictSourceEntryAnnulus_quadVelTensor (v : VelSpaceB1) (i j : Fin 3) :
    restrictSourceEntryAnnulus (quadVelTensor v i j) =
      quadVelTensorAnnulus (restrictVelAnnulus v) i j := by
  let B1 := (vec3OuterEntryCLM i j).holderL (volume.restrict ballOne) 3 3 expThreeHalves
  let BAnn := (vec3OuterEntryCLM i j).holderL (volume.restrict annulus341) 3 3 expThreeHalves
  let vAnn : VelSpaceAnnulus := restrictVelAnnulus v
  let qB1 : SourceEntrySpace := quadVelTensor v i j
  have hqB1 : qB1 = B1.holderL (volume.restrict unitTimeInterval) 3 3 expThreeHalves v v := rfl
  have hvAnn : vAnn = spatialRestrictVelAnnulus.compLpL 3 (volume.restrict unitTimeInterval) v :=
    rfl
  have hqAnn : quadVelTensorAnnulus vAnn i j =
      BAnn.holderL (volume.restrict unitTimeInterval) 3 3 expThreeHalves vAnn vAnn := rfl
  have hres : restrictSourceEntryAnnulus qB1 =
      spatialRestrictEntryAnnulus.compLpL expThreeHalves (volume.restrict unitTimeInterval) qB1 :=
    rfl
  refine Lp.ext ?_
  have h1 : ∀ᵐ t ∂(volume.restrict unitTimeInterval),
      (restrictSourceEntryAnnulus qB1) t = spatialRestrictEntryAnnulus (qB1 t) := by
    rw [hres]; exact spatialRestrictEntryAnnulus.coeFn_compLpL qB1
  have h2 : ∀ᵐ t ∂(volume.restrict unitTimeInterval),
      qB1 t = B1 (v t) (v t) := by
    rw [hqB1]; exact B1.coeFn_holder (r := expThreeHalves) v v
  have h3 : ∀ᵐ t ∂(volume.restrict unitTimeInterval),
      (quadVelTensorAnnulus vAnn i j) t = BAnn (vAnn t) (vAnn t) := by
    rw [hqAnn]; exact BAnn.coeFn_holder (r := expThreeHalves) vAnn vAnn
  have h4 : ∀ᵐ t ∂(volume.restrict unitTimeInterval),
      vAnn t = spatialRestrictVelAnnulus (v t) := by
    rw [hvAnn]; exact spatialRestrictVelAnnulus.coeFn_compLpL v
  filter_upwards [h1, h2, h3, h4] with t ht₁ ht₂ ht₃ ht₄
  have hlhs_t : (restrictSourceEntryAnnulus qB1) t =
      spatialRestrictEntryAnnulus (B1 (v t) (v t)) :=
    ht₁.trans (congrArg spatialRestrictEntryAnnulus ht₂)
  have hrhs_t : (quadVelTensorAnnulus vAnn i j) t =
      BAnn (spatialRestrictVelAnnulus (v t)) (spatialRestrictVelAnnulus (v t)) :=
    ht₃.trans (congrArg₂ (fun a b ↦ BAnn a b) ht₄ ht₄)
  change (restrictSourceEntryAnnulus qB1) t = (quadVelTensorAnnulus vAnn i j) t
  rw [hlhs_t, hrhs_t]
  refine Lp.ext ?_
  have hle : volume.restrict annulus341 ≤ volume.restrict ballOne :=
    Measure.restrict_mono annulus341_subset_ballOne le_rfl
  have hae_v : spatialRestrictVelAnnulus (v t) =ᵐ[volume.restrict annulus341] v t :=
    Lp.coeFn_LpToLpOfMeasureLeSMul _ _ (v t)
  have hB1 := (vec3OuterEntryCLM i j).holderL_ae_eq_of_measure_le
    (p := 3) (q := 3) (r := expThreeHalves) hle (v t) (v t)
    Filter.EventuallyEq.rfl Filter.EventuallyEq.rfl
  have hAnn := (vec3OuterEntryCLM i j).holderL_ae_eq_of_measure_le
    (p := 3) (q := 3) (r := expThreeHalves) le_rfl
    (spatialRestrictVelAnnulus (v t)) (spatialRestrictVelAnnulus (v t)) hae_v hae_v
  have hae_res_q : spatialRestrictEntryAnnulus (B1 (v t) (v t)) =ᵐ[volume.restrict annulus341]
      B1 (v t) (v t) :=
    Lp.coeFn_LpToLpOfMeasureLeSMul _ _ (B1 (v t) (v t))
  filter_upwards [hae_res_q, hB1, hAnn] with x hx₁ hx₂ hx₃
  exact hx₁.trans (hx₂.trans hx₃.symm)

private lemma mulOneSubCutoffAnnular_quadVelTensor (η : NormalizedCutoff) (v : VelSpaceB1) :
    mulOneSubCutoffAnnular η (quadVelTensor v) =
      mulOneSubCutoffOnAnnular η (quadVelTensorAnnulus (restrictVelAnnulus v)) := by
  ext i j : 2
  have hlhs : mulOneSubCutoffAnnular η (quadVelTensor v) i j =
      mulOneSubCutoffOnAnnularEntry η (restrictSourceEntryAnnulus (quadVelTensor v i j)) := rfl
  have hrhs : mulOneSubCutoffOnAnnular η (quadVelTensorAnnulus (restrictVelAnnulus v)) i j =
      mulOneSubCutoffOnAnnularEntry η (quadVelTensorAnnulus (restrictVelAnnulus v) i j) := rfl
  rw [hlhs, hrhs, restrictSourceEntryAnnulus_quadVelTensor]

/-- Fixed-cutoff quadratic commutator constant controlling `C_η(v ⊗ v)` in terms of the squared
annular `L^3` velocity norm. -/
def quadraticCommutatorConst (η : NormalizedCutoff) : ℝ :=
  fixedGeomCommutatorConst η * ‖mulOneSubCutoffOnAnnular η‖

/-- Nonnegativity of `quadraticCommutatorConst η`. -/
theorem quadraticCommutatorConst_nonneg (η : NormalizedCutoff) :
    0 ≤ quadraticCommutatorConst η :=
  mul_nonneg (fixedGeomCommutatorConst_nonneg η) (norm_nonneg _)

/-- Core quadratic cutoff-Riesz commutator bound: for every velocity `v ∈ L^3(I; L^3(B_1; ℝ³))`,
`‖C_η(v ⊗ v)‖_{Y_{\mathrm{prs}}} ≤ quadraticCommutatorConst η * ‖v|_{A_{3/4,1}}‖_{L^3}^2`. -/
theorem norm_cutoffCommutator_quadVelTensor_le (η : NormalizedCutoff) (v : VelSpaceB1) :
    ‖cutoffCommutator η (quadVelTensor v)‖ ≤
      quadraticCommutatorConst η * ‖restrictVelAnnulus v‖ ^ 2 := by
  have h0 : 0 ≤ fixedGeomCommutatorConst η := fixedGeomCommutatorConst_nonneg η
  calc ‖cutoffCommutator η (quadVelTensor v)‖
      ≤ fixedGeomCommutatorConst η * ‖mulOneSubCutoffAnnular η (quadVelTensor v)‖ :=
        norm_cutoffCommutator_le η (quadVelTensor v)
    _ = fixedGeomCommutatorConst η *
          ‖mulOneSubCutoffOnAnnular η (quadVelTensorAnnulus (restrictVelAnnulus v))‖ := by
        rw [mulOneSubCutoffAnnular_quadVelTensor]
    _ ≤ fixedGeomCommutatorConst η *
          (‖mulOneSubCutoffOnAnnular η‖ * ‖quadVelTensorAnnulus (restrictVelAnnulus v)‖) :=
        mul_le_mul_of_nonneg_left ((mulOneSubCutoffOnAnnular η).le_opNorm _) h0
    _ ≤ fixedGeomCommutatorConst η *
          (‖mulOneSubCutoffOnAnnular η‖ * ‖restrictVelAnnulus v‖ ^ 2) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (norm_quadVelTensorAnnulus_le (restrictVelAnnulus v))
            (norm_nonneg _)) h0
    _ = quadraticCommutatorConst η * ‖restrictVelAnnulus v‖ ^ 2 := by
        rw [quadraticCommutatorConst, mul_assoc]

private lemma sub_eq_sub_sub_sub {G : Type*} [AddCommGroup G] (a b c : G) :
    c - b = (a - b) - (a - c) := by
  abel

/-- Decomposition of the active source residual into the Riesz pressure of the active covariance
mismatch minus the cutoff-Riesz commutator. -/
theorem activeSourceResidual_eq (η : NormalizedCutoff) (f Fcl : SourceTensorSpace) :
    activeSourceResidual η f Fcl =
      rieszPressureCLM (activeSourceMismatch η f Fcl) - cutoffCommutator η f := by
  have hsub : rieszPressureCLM (activeSourceMismatch η f Fcl) =
      rieszPressureCLM (mulCutoffSource η f) - rieszPressureCLM Fcl := by
    rw [activeSourceMismatch_def]
    exact clm_map_sub rieszPressureCLM (mulCutoffSource η f) Fcl
  exact (activeSourceResidual_def η f Fcl).trans <|
    (sub_eq_sub_sub_sub (rieszPressureCLM (mulCutoffSource η f)) (rieszPressureCLM Fcl)
      (mulCutoffPressure η (rieszPressureCLM f))).trans <|
      congrArg₂ Sub.sub hsub.symm (cutoffCommutator_apply η f).symm

/-- Norm bound on the active source residual via `L^{3/2}` boundedness of `rieszPressureCLM` and
the cutoff commutator norm. -/
theorem norm_activeSourceResidual_le (η : NormalizedCutoff) (f Fcl : SourceTensorSpace) :
    ‖activeSourceResidual η f Fcl‖ ≤
      rieszBoundConst * ‖activeSourceMismatch η f Fcl‖ + ‖cutoffCommutator η f‖ := by
  rw [activeSourceResidual_eq]
  refine (norm_sub_le _ _).trans ?_
  gcongr
  exact norm_rieszPressureCLM_apply_le _

/-- Bounded clean-projection tail estimate in terms of the clean Riesz pressure norm
`‖rieszPressureCLM Fcl‖`. -/
theorem norm_cleanProjResidual_le (Pcl : PressureObsSpace →L[ℝ] PressureObsSpace)
    (Fcl : SourceTensorSpace) :
    ‖cleanProjResidual Pcl Fcl‖ ≤ (1 + ‖Pcl‖) * ‖rieszPressureCLM Fcl‖ := by
  rw [cleanProjResidual_apply]
  calc ‖rieszPressureCLM Fcl - Pcl (rieszPressureCLM Fcl)‖
      ≤ ‖rieszPressureCLM Fcl‖ + ‖Pcl (rieszPressureCLM Fcl)‖ := norm_sub_le _ _
    _ ≤ ‖rieszPressureCLM Fcl‖ + ‖Pcl‖ * ‖rieszPressureCLM Fcl‖ := by
        gcongr
        exact Pcl.le_opNorm _
    _ = (1 + ‖Pcl‖) * ‖rieszPressureCLM Fcl‖ := by ring

/-- Bounded clean-projection tail estimate in terms of the clean source tensor norm `‖Fcl‖` via
the Calderón-Zygmund bound `rieszBoundConst`. -/
theorem norm_cleanProjResidual_le_source (Pcl : PressureObsSpace →L[ℝ] PressureObsSpace)
    (Fcl : SourceTensorSpace) :
    ‖cleanProjResidual Pcl Fcl‖ ≤ (1 + ‖Pcl‖) * rieszBoundConst * ‖Fcl‖ := by
  calc ‖cleanProjResidual Pcl Fcl‖
      ≤ (1 + ‖Pcl‖) * ‖rieszPressureCLM Fcl‖ := norm_cleanProjResidual_le Pcl Fcl
    _ ≤ (1 + ‖Pcl‖) * (rieszBoundConst * ‖Fcl‖) :=
        mul_le_mul_of_nonneg_left (norm_rieszPressureCLM_apply_le Fcl) (by positivity)
    _ = (1 + ‖Pcl‖) * rieszBoundConst * ‖Fcl‖ := by ring

/-- Direct-observation norm identity `‖E_{\mathrm{harm}}‖ = ‖h_{\mathrm{harm}}‖` for the harmonic
gauge residual. -/
@[simp]
theorem norm_harmResidualDirect (hharm : PressureObsSpace) :
    ‖harmResidualDirect hharm‖ = ‖hharm‖ := by
  rw [harmResidualDirect_def]; exact norm_neg hharm

/-- Observation-map bound on the harmonic gauge residual in terms of the retained harmonic tail
`(I - Piharm) pharm`. -/
theorem norm_harmResidualObs_le {Yharm : Type*} [NormedAddCommGroup Yharm]
    [NormedSpace ℝ Yharm] (Jharm : Yharm →L[ℝ] PressureObsSpace)
    (Piharm : Yharm →L[ℝ] Yharm) (pharm : Yharm) :
    ‖harmResidualObs Jharm Piharm pharm‖ ≤
      ‖Jharm‖ * ‖(ContinuousLinearMap.id ℝ Yharm - Piharm) pharm‖ := by
  rw [harmResidualObs_def, norm_neg, retainedHarmonicTail_def]
  exact Jharm.le_opNorm _

/-- Observation-map bound on the harmonic gauge residual in terms of the unprojected harmonic
pressure component `pharm`. -/
theorem norm_harmResidualObs_le_source {Yharm : Type*} [NormedAddCommGroup Yharm]
    [NormedSpace ℝ Yharm] (Jharm : Yharm →L[ℝ] PressureObsSpace)
    (Piharm : Yharm →L[ℝ] Yharm) (pharm : Yharm) :
    ‖harmResidualObs Jharm Piharm pharm‖ ≤
      ‖Jharm‖ * (1 + ‖Piharm‖) * ‖pharm‖ := by
  calc ‖harmResidualObs Jharm Piharm pharm‖
      ≤ ‖Jharm‖ * ‖(ContinuousLinearMap.id ℝ Yharm - Piharm) pharm‖ :=
        norm_harmResidualObs_le Jharm Piharm pharm
    _ = ‖Jharm‖ * ‖pharm - Piharm pharm‖ := rfl
    _ ≤ ‖Jharm‖ * (‖pharm‖ + ‖Piharm pharm‖) := by
        gcongr
        exact norm_sub_le _ _
    _ ≤ ‖Jharm‖ * (‖pharm‖ + ‖Piharm‖ * ‖pharm‖) := by
        gcongr
        exact Piharm.le_opNorm pharm
    _ = ‖Jharm‖ * (1 + ‖Piharm‖) * ‖pharm‖ := by ring

end Papers.arxiv_2606_15456

end
