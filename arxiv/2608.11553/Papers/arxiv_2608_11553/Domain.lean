module

/- Source paper attribution (adapted work):
Title: Pure-swirl loss of boundedness under $L^1_tL^2_x$ forcing: exact mixed-norm ranges
Authors: Hugo Beirão da Veiga, Jiaqi Yang
Source: arXiv:2608.11553 (August 2026), https://arxiv.org/abs/2608.11553
Copyright: Copyright (c) 2026 Hugo Beirão da Veiga, Jiaqi Yang
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
License URL: https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided as-is without warranties (see Section 5 of CC BY 4.0).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: The original authors do not endorse this adapted work.
See README.md. -/

public import PaperLib.Analysis.IncompressibleNavierStokesRegularity.Defs
public import PaperLib.Analysis.PDE.AxisymmetricEuler
public import PaperLib.Analysis.PDE.IncompressibleFluid
public import PaperLib.MeasureTheory.Function.MixedLp
public import Mathlib.Analysis.InnerProductSpace.Adjoint

import PaperLib.Analysis.PDE.AxisymmetricHarmonic.RemovableSingularity
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Cylindrical Domain, Radial `Lᵖ`/`L∞` Reduction, Classical NS/Stokes, and Pure-Swirl Ansatz

Geometric setting $D = B_2(0, 1) \times (0, 1) \subset \mathbb{R}^3$, vertical no-slip boundary
$\Gamma_V$, horizontal free-slip boundary $\Gamma_H$, cylindrical Lebesgue integration and
$L^p$/$L^\infty$ norm characterizations on $D$, classical Navier–Stokes and Stokes formulations with
mixed boundary conditions, and the pure-swirl reduction.

## Main declarations

* `cylinderSet`, `cylinderDomain`, `cylinderClosure`, `verticalBoundary`, `horizontalBoundary`,
  `horizontalNormal`, `cylDomainMeas`, `timeIntervalMeas`.
* `lintegral_cylinderSet_radial`, `map_cylRadius_cylDomainMeas`,
  `integrableOn_cylinderSet_radial_iff`, `setIntegral_cylinderSet_radial`,
  `eLpNorm_cylinderSet_radial`, `memLp_cylinderSet_radial_iff`,
  `eLpNorm_top_open_of_continuousOn`, `eLpNorm_pureSwirlVec`.
* `symmStrainApply`, `SatisfiesHorizontalFreeSlip`, `SatisfiesCylinderBoundary`,
  `satisfiesHorizontalFreeSlip_iff_derivZ`, `IsClassicalNSOnCylinder`,
  `IsClassicalStokesOnCylinder`.
* `pureSwirlVec`, `pureSwirlIntegrand`, `pureSwirlPressure`, `velGradNormSq_pureSwirlVec`,
  `laplacian_pureSwirlVec`, `pureSwirl_reduces_NS_and_Stokes`.

## Source correspondence (`main.tex`)

* Section 1 (`\eqref{eq:NS}`–`\eqref{eq:boundary}`): `cylinderSet`, `verticalBoundary`,
  `horizontalBoundary`, `SatisfiesCylinderBoundary`, `satisfiesHorizontalFreeSlip_iff_derivZ`,
  `IsClassicalNSOnCylinder`, `IsClassicalStokesOnCylinder`.
* Remark `\label{rem:old-remark}` and Section 2
  (`\eqref{eq:pure-swirl}`–`\eqref{eq:scalar-standard}`):
  `pureSwirlVec`, `pureSwirlPressure`, `pureSwirl_reduces_NS_and_Stokes`.
* Equation `\eqref{eq:grad-swirl}`: `velGradNormSq_pureSwirlVec`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2608_11553

open EuclideanSpace Filter IncompressibleNavierStokes InnerProductSpace Laplacian
  MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff ENNReal Gradient InnerProductSpace NNReal RealInnerProductSpace Topology

/-! ### 1. Cylinder domain, boundary pieces, and measures -/

/-- Open unit circular cylinder $D = B_2(0, 1) \times (0, 1) \subset \mathbb{R}^3$. -/
def cylinderSet : Set Vec3 :=
  {x | TauCeti.PDE.cylRadius x < 1 ∧ 0 < x 2 ∧ x 2 < 1}

theorem cylinderSet_def :
    cylinderSet = {x : Vec3 | TauCeti.PDE.cylRadius x < 1 ∧ 0 < x 2 ∧ x 2 < 1} := rfl

@[simp, grind =]
theorem mem_cylinderSet_iff {x : Vec3} :
    x ∈ cylinderSet ↔ TauCeti.PDE.cylRadius x < 1 ∧ 0 < x 2 ∧ x 2 < 1 := Iff.rfl

private lemma continuous_cylRadius : Continuous TauCeti.PDE.cylRadius := by
  have h : TauCeti.PDE.cylRadius = fun x : Vec3 ↦ Real.sqrt (x 0 ^ 2 + x 1 ^ 2) :=
    funext TauCeti.PDE.cylRadius_def
  rw [h]
  fun_prop

private lemma continuous_vec3Coord (i : Fin 3) : Continuous (fun x : Vec3 ↦ x i) :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).continuous

theorem isOpen_cylinderSet : IsOpen cylinderSet := by
  have h1 : IsOpen {x : Vec3 | TauCeti.PDE.cylRadius x < 1} :=
    isOpen_lt continuous_cylRadius continuous_const
  have h2 : IsOpen {x : Vec3 | 0 < x 2} :=
    isOpen_lt continuous_const (continuous_vec3Coord 2)
  have h3 : IsOpen {x : Vec3 | x 2 < 1} :=
    isOpen_lt (continuous_vec3Coord 2) continuous_const
  exact h1.inter (h2.inter h3)

@[measurability]
theorem measurableSet_cylinderSet : MeasurableSet cylinderSet :=
  isOpen_cylinderSet.measurableSet

/-- The open cylinder domain $D$ bundled as an element of `TopologicalSpace.Opens Vec3`. -/
def cylinderDomain : Opens Vec3 :=
  ⟨cylinderSet, isOpen_cylinderSet⟩

@[simp, grind =]
theorem coe_cylinderDomain : (cylinderDomain : Set Vec3) = cylinderSet := rfl

/-- Closed unit circular cylinder $\overline{D} = \overline{B_2(0, 1)} \times [0, 1]$. -/
def cylinderClosure : Set Vec3 :=
  {x | TauCeti.PDE.cylRadius x ≤ 1 ∧ 0 ≤ x 2 ∧ x 2 ≤ 1}

@[simp, grind =]
theorem mem_cylinderClosure_iff {x : Vec3} :
    x ∈ cylinderClosure ↔ TauCeti.PDE.cylRadius x ≤ 1 ∧ 0 ≤ x 2 ∧ x 2 ≤ 1 := Iff.rfl

theorem isClosed_cylinderClosure : IsClosed cylinderClosure := by
  have h1 : IsClosed {x : Vec3 | TauCeti.PDE.cylRadius x ≤ 1} :=
    isClosed_le continuous_cylRadius continuous_const
  have h2 : IsClosed {x : Vec3 | 0 ≤ x 2} :=
    isClosed_le continuous_const (continuous_vec3Coord 2)
  have h3 : IsClosed {x : Vec3 | x 2 ≤ 1} :=
    isClosed_le (continuous_vec3Coord 2) continuous_const
  exact h1.inter (h2.inter h3)

theorem cylinderClosure_subset_closedBall : cylinderClosure ⊆ closedBall 0 2 := fun x hx ↦ by
  rw [mem_closedBall_zero_iff]
  have hsq : ‖x‖ ^ 2 ≤ 2 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs]
    have hrad : x 0 ^ 2 + x 1 ^ 2 ≤ 1 := by
      rw [← TauCeti.PDE.cylRadius_sq]
      nlinarith [TauCeti.PDE.cylRadius_nonneg x, hx.1]
    have hz : x 2 ^ 2 ≤ 1 := by nlinarith [hx.2.1, hx.2.2]
    linarith
  nlinarith [norm_nonneg x]

theorem isCompact_cylinderClosure : IsCompact cylinderClosure :=
  isCompact_closedBall (0 : Vec3) 2 |>.of_isClosed_subset isClosed_cylinderClosure
    cylinderClosure_subset_closedBall

theorem cylinderSet_subset_cylinderClosure : cylinderSet ⊆ cylinderClosure := fun _ hx ↦
  ⟨hx.1.le, hx.2.1.le, hx.2.2.le⟩

theorem closure_cylinderSet_eq : closure cylinderSet = cylinderClosure := by
  refine Subset.antisymm (isClosed_cylinderClosure.closure_subset_iff.mpr
    cylinderSet_subset_cylinderClosure) fun x hx ↦ ?_
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / ε)
  let δ : ℝ := 1 / (N + 2 : ℝ)
  have hδ_pos : 0 < δ := by positivity
  have hδ_lt : δ < 1 := by
    rw [div_lt_one (by positivity)]
    linarith
  let y : Vec3 := WithLp.toLp 2
    ![(1 - δ) * x 0, (1 - δ) * x 1, (1 - δ) * x 2 + δ / 2]
  have hy0 : y 0 = (1 - δ) * x 0 := rfl
  have hy1 : y 1 = (1 - δ) * x 1 := rfl
  have hy2 : y 2 = (1 - δ) * x 2 + δ / 2 := rfl
  have hy_rad : TauCeti.PDE.cylRadius y = (1 - δ) * TauCeti.PDE.cylRadius x := by
    rw [TauCeti.PDE.cylRadius_def, TauCeti.PDE.cylRadius_def, hy0, hy1]
    have h1 : ((1 - δ) * x 0) ^ 2 + ((1 - δ) * x 1) ^ 2 = (1 - δ) ^ 2 * (x 0 ^ 2 + x 1 ^ 2) := by
      ring
    rw [h1, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith)]
  have hy_mem : y ∈ cylinderSet := by
    refine ⟨?_, ?_, ?_⟩
    · rw [hy_rad]
      nlinarith [hx.1, TauCeti.PDE.cylRadius_nonneg x]
    · rw [hy2]; nlinarith [hx.2.1]
    · rw [hy2]; nlinarith [hx.2.2]
  have hy_dist : dist x y < ε := by
    rw [dist_eq_norm]
    have hsq : ‖x - y‖ ^ 2 ≤ (2 * δ) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
      rw [hy0, hy1, hy2]
      have h01 : (x 0 - (1 - δ) * x 0) ^ 2 + (x 1 - (1 - δ) * x 1) ^ 2 =
          δ ^ 2 * (x 0 ^ 2 + x 1 ^ 2) := by ring
      have hrad : x 0 ^ 2 + x 1 ^ 2 ≤ 1 := by
        rw [← TauCeti.PDE.cylRadius_sq]
        nlinarith [TauCeti.PDE.cylRadius_nonneg x, hx.1]
      have hz : (x 2 - ((1 - δ) * x 2 + δ / 2)) ^ 2 = δ ^ 2 * (x 2 - 1 / 2) ^ 2 := by ring
      have hz_bd : (x 2 - 1 / 2) ^ 2 ≤ 1 / 4 := by nlinarith [hx.2.1, hx.2.2]
      rw [h01, hz]
      nlinarith [sq_nonneg δ]
    have hle : ‖x - y‖ ≤ 2 * δ := by nlinarith [norm_nonneg (x - y)]
    refine hle.trans_lt ?_
    have hN' : 2 / ε < (N + 2 : ℝ) := lt_trans hN (by linarith)
    calc 2 * δ = 2 / (N + 2 : ℝ) := by simp only [δ]; ring
      _ < ε := (div_lt_iff₀ (by positivity)).mpr (((div_lt_iff₀ hε).mp hN').trans_eq (mul_comm _ _))
  exact ⟨y, hy_mem, hy_dist⟩

/-- Vertical lateral boundary $\Gamma_V = \partial B_2(0, 1) \times (0, 1)$ where no-slip is
imposed. -/
def verticalBoundary : Set Vec3 :=
  {x | TauCeti.PDE.cylRadius x = 1 ∧ 0 < x 2 ∧ x 2 < 1}

@[simp, grind =]
theorem mem_verticalBoundary_iff {x : Vec3} :
    x ∈ verticalBoundary ↔ TauCeti.PDE.cylRadius x = 1 ∧ 0 < x 2 ∧ x 2 < 1 := Iff.rfl

theorem verticalBoundary_subset_cylinderClosure : verticalBoundary ⊆ cylinderClosure :=
  fun _ hx ↦ ⟨hx.1.le, hx.2.1.le, hx.2.2.le⟩

/-- Horizontal top and bottom boundary $\Gamma_H = B_2(0, 1) \times \{0, 1\}$ where free-slip is
imposed. -/
def horizontalBoundary : Set Vec3 :=
  {x | TauCeti.PDE.cylRadius x < 1 ∧ (x 2 = 0 ∨ x 2 = 1)}

@[simp, grind =]
theorem mem_horizontalBoundary_iff {x : Vec3} :
    x ∈ horizontalBoundary ↔ TauCeti.PDE.cylRadius x < 1 ∧ (x 2 = 0 ∨ x 2 = 1) := Iff.rfl

theorem horizontalBoundary_subset_cylinderClosure : horizontalBoundary ⊆ cylinderClosure :=
  fun _ ⟨hr, hz⟩ ↦ ⟨hr.le, by rcases hz with h0 | h1 <;> exact ⟨by linarith, by linarith⟩⟩

/-- Outward unit normal on the horizontal boundary $\Gamma_H$: $-e_3$ on $\{x_3 = 0\}$ and $e_3$
on $\{x_3 = 1\}$. -/
def horizontalNormal (x : Vec3) : Vec3 :=
  if x 2 = 0 then -TauCeti.PDE.cylBasisZ else TauCeti.PDE.cylBasisZ

theorem horizontalNormal_zero {x : Vec3} (hx : x 2 = 0) :
    horizontalNormal x = -TauCeti.PDE.cylBasisZ := by
  simp [horizontalNormal, hx]

theorem horizontalNormal_one {x : Vec3} (hx : x 2 = 1) :
    horizontalNormal x = TauCeti.PDE.cylBasisZ := by
  simp [horizontalNormal, hx]

theorem norm_horizontalNormal (x : Vec3) : ‖horizontalNormal x‖ = 1 := by
  dsimp only [horizontalNormal]
  split_ifs <;> simp

/-- Lebesgue measure restricted to the open cylinder $D$. -/
def cylDomainMeas : Measure Vec3 :=
  volume.restrict cylinderSet

theorem cylDomainMeas_def : cylDomainMeas = volume.restrict cylinderSet := rfl

/-- One-dimensional Lebesgue measure restricted to $(0, T)$. -/
def timeIntervalMeas (T : ℝ) : Measure ℝ :=
  volume.restrict (Ioo 0 T)

theorem timeIntervalMeas_def (T : ℝ) : timeIntervalMeas T = volume.restrict (Ioo 0 T) := rfl

instance : IsFiniteMeasure cylDomainMeas := by
  dsimp only [cylDomainMeas]
  exact ⟨by
    calc (volume.restrict cylinderSet) univ
        = volume cylinderSet := Measure.restrict_apply_univ _
      _ ≤ volume (closedBall (0 : Vec3) 2) :=
          measure_mono (cylinderSet_subset_cylinderClosure.trans cylinderClosure_subset_closedBall)
      _ < ⊤ := measure_closedBall_lt_top⟩

instance (T : ℝ) : IsFiniteMeasure (timeIntervalMeas T) := by
  dsimp only [timeIntervalMeas]
  exact ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioo_lt_top⟩

theorem cylDomainMeas_ne_zero : cylDomainMeas ≠ 0 := by
  intro h0
  let p : Vec3 := WithLp.toLp 2 ![0, 0, (1 / 2 : ℝ)]
  have hp : p ∈ cylinderSet := by
    refine ⟨?_, ?_, ?_⟩
    · simp [p, TauCeti.PDE.cylRadius_def]
    · simp [p]
    · simp [p]; norm_num
  have hpos : 0 < cylDomainMeas cylinderSet := by
    rw [cylDomainMeas, Measure.restrict_apply_self]
    exact isOpen_cylinderSet.measure_pos volume ⟨p, hp⟩
  rw [h0, FunLike.coe_zero, Pi.zero_apply] at hpos
  exact lt_irrefl 0 hpos

theorem cylDomainMeas_cylRadius_eq_zero :
    cylDomainMeas {x : Vec3 | TauCeti.PDE.cylRadius x = 0} = 0 := by
  refine measure_mono_null (fun _ hx ↦ hx) ?_
  have hs : MeasurableSet {x : Vec3 | TauCeti.PDE.cylRadius x = 0} :=
    continuous_cylRadius.measurable (measurableSet_singleton 0)
  rw [cylDomainMeas, Measure.restrict_apply hs]
  exact measure_mono_null inter_subset_left TauCeti.PDE.volume_cylRadius_eq_zero

/-! ### 2. Cylindrical integration and radial `L^p` / `L^∞` formulas on `D` -/

/-- Cylindrical-coordinate `lintegral` on `D` for radial measurable nonnegative functions. -/
theorem lintegral_cylinderSet_radial {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x in cylinderSet, g (TauCeti.PDE.cylRadius x) ∂volume =
      ENNReal.ofReal (2 * Real.pi) *
        ∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal r * g r ∂volume := by
  let F : ℝ × ℝ → ℝ≥0∞ := fun q ↦ if q.1 < 1 ∧ 0 < q.2 ∧ q.2 < 1 then g q.1 else 0
  have hF : Measurable F := by
    have hset : MeasurableSet {q : ℝ × ℝ | q.1 < 1 ∧ 0 < q.2 ∧ q.2 < 1} :=
      (measurableSet_lt measurable_fst measurable_const).inter
        ((measurableSet_lt measurable_const measurable_snd).inter
          (measurableSet_lt measurable_snd measurable_const))
    exact Measurable.ite hset (hg.comp measurable_fst) measurable_const
  have hind : ∫⁻ x in cylinderSet, g (TauCeti.PDE.cylRadius x) ∂volume =
      ∫⁻ x : Vec3, F (TauCeti.PDE.cylCoords x) ∂volume := by
    rw [← lintegral_indicator measurableSet_cylinderSet]
    refine lintegral_congr fun x ↦ ?_
    by_cases hx : x ∈ cylinderSet
    · rw [indicator_of_mem hx]
      have hx' : TauCeti.PDE.cylRadius x < 1 ∧ 0 < x 2 ∧ x 2 < 1 := hx
      simp [F, TauCeti.PDE.cylCoords_apply, hx']
    · rw [indicator_of_notMem hx]
      have hx' : ¬ (TauCeti.PDE.cylRadius x < 1 ∧ 0 < x 2 ∧ x 2 < 1) := hx
      simp [F, TauCeti.PDE.cylCoords_apply, hx']
  rw [hind, TauCeti.PDE.lintegral_axisymmetricScalarField hF]
  congr 1
  have hinner : ∀ z : ℝ,
      ∫⁻ ρ in Ioi (0 : ℝ), ENNReal.ofReal ρ * F (ρ, z) ∂volume =
        (Ioo (0 : ℝ) 1).indicator
          (fun _ ↦ ∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal r * g r ∂volume) z := fun z ↦ by
    by_cases hz : z ∈ Ioo (0 : ℝ) 1
    · rw [indicator_of_mem hz]
      have hcongr : ∫⁻ ρ in Ioi (0 : ℝ), ENNReal.ofReal ρ * F (ρ, z) ∂volume =
          ∫⁻ ρ in Ioi (0 : ℝ), (Ioo (0 : ℝ) 1).indicator (fun r ↦ ENNReal.ofReal r * g r) ρ
            ∂volume := by
        refine setLIntegral_congr_fun measurableSet_Ioi fun ρ hρ ↦ ?_
        by_cases hρ1 : ρ < 1
        · have hmem : ρ ∈ Ioo (0 : ℝ) 1 := ⟨hρ, hρ1⟩
          simp [F, hmem, hρ1, hz.1, hz.2]
        · have hnot : ρ ∉ Ioo (0 : ℝ) 1 := fun h ↦ hρ1 h.2
          simp [F, hnot, hρ1]
      rw [hcongr, setLIntegral_indicator measurableSet_Ioo,
        inter_eq_self_of_subset_left Ioo_subset_Ioi_self]
    · rw [indicator_of_notMem hz]
      refine setLIntegral_eq_zero measurableSet_Ioi fun ρ _ ↦ ?_
      have hnot : ¬ (ρ < 1 ∧ 0 < z ∧ z < 1) := fun ⟨_, h1, h2⟩ ↦ hz ⟨h1, h2⟩
      simp [F, hnot]
  simp_rw [hinner]
  rw [lintegral_indicator measurableSet_Ioo, setLIntegral_const, Real.volume_Ioo, sub_zero,
    ENNReal.ofReal_one, mul_one]

/-- Pushforward of `cylDomainMeas` under `cylRadius` equals `2π` times Lebesgue measure on `(0, 1)`
weighted by `r`. -/
theorem map_cylRadius_cylDomainMeas :
    Measure.map TauCeti.PDE.cylRadius cylDomainMeas =
      ENNReal.ofReal (2 * Real.pi) •
        ((volume.restrict (Ioo (0 : ℝ) 1)).withDensity fun r : ℝ ↦
          ((r.toNNReal : ℝ≥0) : ℝ≥0∞)) := by
  ext s hs
  rw [Measure.map_apply continuous_cylRadius.measurable hs, smul_apply, smul_eq_mul,
    withDensity_apply _ hs]
  have hind : cylDomainMeas (TauCeti.PDE.cylRadius ⁻¹' s) =
      ∫⁻ x in cylinderSet, (s.indicator (fun _ ↦ (1 : ℝ≥0∞))) (TauCeti.PDE.cylRadius x)
        ∂volume := by
    rw [cylDomainMeas, ← lintegral_indicator_one (continuous_cylRadius.measurable hs)]
    refine lintegral_congr fun x ↦ ?_
    by_cases hx : TauCeti.PDE.cylRadius x ∈ s <;> simp [hx]
  rw [hind, lintegral_cylinderSet_radial (measurable_const.indicator hs)]
  congr 1
  rw [← lintegral_indicator hs]
  refine setLIntegral_congr_fun measurableSet_Ioo fun r _ ↦ ?_
  have hr_eq : ENNReal.ofReal r = ((r.toNNReal : ℝ≥0) : ℝ≥0∞) := rfl
  by_cases hrs : r ∈ s <;> simp [hrs, hr_eq]

private def cylRadialMeas : Measure ℝ :=
  ENNReal.ofReal (2 * Real.pi) •
    ((volume.restrict (Ioo (0 : ℝ) 1)).withDensity fun r : ℝ ↦
      ((r.toNNReal : ℝ≥0) : ℝ≥0∞))

private lemma cylRadialMeas_ac : cylRadialMeas ≪ volume.restrict (Ioo (0 : ℝ) 1) := by
  intro s hs
  simp only [cylRadialMeas, smul_apply, smul_eq_mul]
  rw [withDensity_absolutelyContinuous _ _ hs, mul_zero]

private lemma volume_Ioo_ac_cylRadialMeas :
    volume.restrict (Ioo (0 : ℝ) 1) ≪ cylRadialMeas := by
  intro s hs
  simp only [cylRadialMeas, smul_apply, smul_eq_mul, mul_eq_zero,
    ENNReal.ofReal_eq_zero] at hs
  rcases hs with hpi | hwd
  · exfalso; linarith [Real.pi_pos]
  · rw [withDensity_apply_eq_zero' (by fun_prop : Measurable fun r : ℝ ↦
      ((r.toNNReal : ℝ≥0) : ℝ≥0∞)).aemeasurable] at hwd
    have hdiff : (volume.restrict (Ioo (0 : ℝ) 1)) (s \ Ioo (0 : ℝ) 1) = 0 := by
      rw [Measure.restrict_apply' measurableSet_Ioo]
      simp
    have hsub : s ⊆ ({x : ℝ | ((x.toNNReal : ℝ≥0) : ℝ≥0∞) ≠ 0} ∩ s) ∪ (s \ Ioo (0 : ℝ) 1) := by
      intro x hx
      by_cases hx_mem : x ∈ Ioo (0 : ℝ) 1
      · left
        refine ⟨?_, hx⟩
        simp only [mem_ofPred_eq, ne_eq, ENNReal.coe_eq_zero, Real.toNNReal_eq_zero, not_le]
        exact hx_mem.1
      · right
        exact ⟨hx, hx_mem⟩
    exact measure_mono_null hsub (measure_union_null hwd hdiff)

private lemma aestronglyMeasurable_cylRadialMeas_iff {F : Type*} [TopologicalSpace F]
    {g : ℝ → F} :
    AEStronglyMeasurable g cylRadialMeas ↔
      AEStronglyMeasurable g (volume.restrict (Ioo (0 : ℝ) 1)) :=
  ⟨fun h ↦ h.mono_ac volume_Ioo_ac_cylRadialMeas, fun h ↦ h.mono_ac cylRadialMeas_ac⟩

private lemma aestronglyMeasurable_cylRadius_comp {F : Type*} [TopologicalSpace F]
    {g : ℝ → F} (hg : AEStronglyMeasurable g (volume.restrict (Ioo (0 : ℝ) 1))) :
    AEStronglyMeasurable (fun x ↦ g (TauCeti.PDE.cylRadius x)) cylDomainMeas := by
  have hrad : AEStronglyMeasurable g (Measure.map TauCeti.PDE.cylRadius cylDomainMeas) := by
    rw [map_cylRadius_cylDomainMeas]
    exact aestronglyMeasurable_cylRadialMeas_iff.mpr hg
  exact hrad.comp_aemeasurable continuous_cylRadius.measurable.aemeasurable

/-- Integrability of a radial function on `D` reduces to `∫_0^1 r |g(r)| dr < ∞`. -/
theorem integrableOn_cylinderSet_radial_iff {g : ℝ → ℝ}
    (hg : AEStronglyMeasurable g (volume.restrict (Ioo (0 : ℝ) 1))) :
    IntegrableOn (fun x ↦ g (TauCeti.PDE.cylRadius x)) cylinderSet volume ↔
      IntegrableOn (fun r ↦ r * g r) (Ioo (0 : ℝ) 1) volume := by
  have hg_rad : AEStronglyMeasurable g (Measure.map TauCeti.PDE.cylRadius cylDomainMeas) := by
    rw [map_cylRadius_cylDomainMeas]
    exact aestronglyMeasurable_cylRadialMeas_iff.mpr hg
  change Integrable (g ∘ TauCeti.PDE.cylRadius) cylDomainMeas ↔ _
  rw [← integrable_map_measure hg_rad continuous_cylRadius.measurable.aemeasurable,
    map_cylRadius_cylDomainMeas, integrable_smul_measure]
  · change Integrable g
        ((volume.restrict (Ioo (0 : ℝ) 1)).withDensity fun r : ℝ ↦
          ((r.toNNReal : ℝ≥0) : ℝ≥0∞)) ↔ _
    rw [integrable_withDensity_iff_integrable_coe_smul (by fun_prop)]
    refine integrable_congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    simp only [smul_eq_mul, Real.coe_toNNReal r hr.1.le]
  · exact (ENNReal.ofReal_pos.mpr (by positivity [Real.pi_pos])).ne'
  · exact ENNReal.ofReal_ne_top

/-- Cylindrical Bochner integral formula on `D` for radial functions. -/
theorem setIntegral_cylinderSet_radial {g : ℝ → ℝ}
    (hg : AEStronglyMeasurable g (volume.restrict (Ioo (0 : ℝ) 1))) :
    ∫ x in cylinderSet, g (TauCeti.PDE.cylRadius x) ∂volume =
      (2 * Real.pi) * ∫ r in Ioo (0 : ℝ) 1, r * g r ∂volume := by
  have hg_rad : AEStronglyMeasurable g (Measure.map TauCeti.PDE.cylRadius cylDomainMeas) := by
    rw [map_cylRadius_cylDomainMeas]
    exact aestronglyMeasurable_cylRadialMeas_iff.mpr hg
  change ∫ x, g (TauCeti.PDE.cylRadius x) ∂cylDomainMeas = _
  rw [← integral_map continuous_cylRadius.measurable.aemeasurable hg_rad,
    map_cylRadius_cylDomainMeas, integral_smul_measure, ENNReal.toReal_ofReal (by positivity),
    integral_withDensity_eq_integral_smul (by fun_prop)]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
  simp only [NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal r hr.1.le]

/-- Exact radial `Lᵐ` seminorm formula on `D` for `1 ≤ m < ∞`. -/
theorem eLpNorm_cylinderSet_radial {g : ℝ → ℝ}
    (hg : AEStronglyMeasurable g (volume.restrict (Ioo (0 : ℝ) 1))) {m : ℝ} (hm : 1 ≤ m) :
    eLpNorm (fun x ↦ g (TauCeti.PDE.cylRadius x)) (ENNReal.ofReal m) cylDomainMeas =
      (ENNReal.ofReal (2 * Real.pi) *
        ∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal r * ‖g r‖ₑ ^ m ∂volume) ^ (1 / m) := by
  have hm_pos : 0 < m := by linarith
  have hp0 : ENNReal.ofReal m ≠ 0 := (ENNReal.ofReal_pos.mpr hm_pos).ne'
  have hp_top : ENNReal.ofReal m ≠ (∞ : ℝ≥0∞) := ENNReal.ofReal_ne_top
  have hg_rad : AEStronglyMeasurable g (Measure.map TauCeti.PDE.cylRadius cylDomainMeas) := by
    rw [map_cylRadius_cylDomainMeas]
    exact aestronglyMeasurable_cylRadialMeas_iff.mpr hg
  change eLpNorm (g ∘ TauCeti.PDE.cylRadius) (ENNReal.ofReal m) cylDomainMeas = _
  rw [← eLpNorm_map_measure hg_rad continuous_cylRadius.measurable.aemeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hg_rad,
    ENNReal.toReal_ofReal hm_pos.le, map_cylRadius_cylDomainMeas, lintegral_smul_measure,
    lintegral_withDensity_eq_lintegral_mul₀' (by fun_prop)
      ((hg.eNorm.pow_const m).mono_ac (withDensity_absolutelyContinuous _ _))]
  congr 2

/-- Characterization of radial `Lᵐ(D)` membership for `1 ≤ m < ∞`. -/
theorem memLp_cylinderSet_radial_iff {g : ℝ → ℝ}
    (hg : AEStronglyMeasurable g (volume.restrict (Ioo (0 : ℝ) 1))) {m : ℝ} (hm : 1 ≤ m) :
    MemLp (fun x ↦ g (TauCeti.PDE.cylRadius x)) (ENNReal.ofReal m) cylDomainMeas ↔
      IntegrableOn (fun r ↦ r * |g r| ^ m) (Ioo (0 : ℝ) 1) volume := by
  have hm_pos : 0 < m := by linarith
  have hg_abs_pow : AEStronglyMeasurable (fun r ↦ |g r| ^ m) (volume.restrict (Ioo (0 : ℝ) 1)) :=
    (continuous_abs.rpow_const fun _ ↦ Or.inr hm_pos.le).comp_aestronglyMeasurable hg
  rw [← integrableOn_cylinderSet_radial_iff hg_abs_pow, MemLp,
    eLpNorm_cylinderSet_radial hg hm, ENNReal.rpow_lt_top_iff_of_pos (one_div_pos.mpr hm_pos),
    ENNReal.mul_lt_top_iff]
  have hpi : ENNReal.ofReal (2 * Real.pi) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (by positivity [Real.pi_pos])).ne'
  have hpi_top : ENNReal.ofReal (2 * Real.pi) < (∞ : ℝ≥0∞) := ENNReal.ofReal_lt_top
  simp only [hpi, hpi_top, false_or, true_and]
  have haes_cyl : AEStronglyMeasurable (fun x ↦ |g (TauCeti.PDE.cylRadius x)| ^ m) cylDomainMeas :=
    aestronglyMeasurable_cylRadius_comp hg_abs_pow
  have hmap_ac : Measure.map TauCeti.PDE.cylRadius cylDomainMeas ≪
      volume.restrict (Ioo (0 : ℝ) 1) := by
    rw [map_cylRadius_cylDomainMeas]
    exact cylRadialMeas_ac
  have hl_eq : ∫⁻ x, ‖|g (TauCeti.PDE.cylRadius x)| ^ m‖ₑ ∂cylDomainMeas =
      ENNReal.ofReal (2 * Real.pi) *
        ∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal r * ‖g r‖ₑ ^ m ∂volume := by
    have h1 : (fun x : Vec3 ↦ ‖|g (TauCeti.PDE.cylRadius x)| ^ m‖ₑ) =
        fun x ↦ ‖g (TauCeti.PDE.cylRadius x)‖ₑ ^ m := by
      ext x
      rw [Real.eNorm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
        ← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hm_pos.le, ← Real.eNorm_eq_ofReal_abs]
    rw [h1, ← lintegral_map' (f := fun r ↦ ‖g r‖ₑ ^ m) ((hg.eNorm.pow_const m).mono_ac hmap_ac)
        continuous_cylRadius.measurable.aemeasurable,
      map_cylRadius_cylDomainMeas, lintegral_smul_measure,
      lintegral_withDensity_eq_lintegral_mul₀' (by fun_prop)
        ((hg.eNorm.pow_const m).mono_ac (withDensity_absolutelyContinuous _ _))]
    congr 1
  change (∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal r * ‖g r‖ₑ ^ m ∂volume < (∞ : ℝ≥0∞) ∨
      ∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal r * ‖g r‖ₑ ^ m ∂volume = 0) ↔
    Integrable (fun x ↦ |g (TauCeti.PDE.cylRadius x)| ^ m) cylDomainMeas
  constructor
  · intro hlt
    refine ⟨haes_cyl, ?_⟩
    rw [HasFiniteIntegral, hl_eq]
    rcases hlt with hlt | h0
    · exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hlt
    · rw [h0, mul_zero]; exact ENNReal.zero_lt_top
  · intro h_int
    have hfin := h_int.hasFiniteIntegral
    rw [HasFiniteIntegral, hl_eq] at hfin
    rcases (ENNReal.mul_lt_top_iff).mp hfin with ⟨_, hlt⟩ | h0 | h0
    · exact Or.inl hlt
    · exact absurd h0 hpi
    · exact Or.inr h0

/-- Pure-swirl 3D vector field $v(x) = W(r(x)) e_\theta(x)$ (with $v(x) = 0$ on the axis
$r(x) = 0$). -/
def pureSwirlVec (W : ℝ → ℝ) (x : Vec3) : Vec3 :=
  if TauCeti.PDE.cylRadius x = 0 then 0 else W (TauCeti.PDE.cylRadius x) • TauCeti.PDE.cylBasisPhi x

theorem pureSwirlVec_def (W : ℝ → ℝ) (x : Vec3) :
    pureSwirlVec W x =
      if TauCeti.PDE.cylRadius x = 0 then 0
      else W (TauCeti.PDE.cylRadius x) • TauCeti.PDE.cylBasisPhi x := rfl

theorem pureSwirlVec_eq_axisymmetricVecField {W : ℝ → ℝ} {x : Vec3}
    (hr : TauCeti.PDE.cylRadius x ≠ 0) :
    pureSwirlVec W x =
      TauCeti.PDE.axisymmetricVecField (fun _ ↦ 0) (fun q ↦ W q.1) (fun _ ↦ 0) x := by
  simp [pureSwirlVec_def, hr, TauCeti.PDE.axisymmetricVecField_def]

theorem norm_pureSwirlVec {W : ℝ → ℝ} {x : Vec3} (hr : TauCeti.PDE.cylRadius x ≠ 0) :
    ‖pureSwirlVec W x‖ = |W (TauCeti.PDE.cylRadius x)| := by
  rw [pureSwirlVec_def, ite_eq_right hr, norm_smul, TauCeti.PDE.norm_cylBasisPhi hr, mul_one,
    Real.norm_eq_abs]

theorem aestronglyMeasurable_pureSwirlVec {W : ℝ → ℝ}
    (hW : AEStronglyMeasurable W (volume.restrict (Ioo (0 : ℝ) 1))) :
    AEStronglyMeasurable (pureSwirlVec W) cylDomainMeas := by
  have hW_cyl := aestronglyMeasurable_cylRadius_comp hW
  have hphi_m : Measurable TauCeti.PDE.cylBasisPhi := by
    have h : TauCeti.PDE.cylBasisPhi = fun x : Vec3 ↦
        WithLp.toLp 2 ![-x 1 / TauCeti.PDE.cylRadius x, x 0 / TauCeti.PDE.cylRadius x, 0] :=
      funext fun _ ↦ rfl
    rw [h]
    refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.measurable.comp
      (measurable_pi_iff.mpr fun i ↦ ?_)
    fin_cases i
    · exact (continuous_vec3Coord 1).measurable.neg.div continuous_cylRadius.measurable
    · exact (continuous_vec3Coord 0).measurable.div continuous_cylRadius.measurable
    · exact measurable_const
  have hae : (fun x ↦ W (TauCeti.PDE.cylRadius x) • TauCeti.PDE.cylBasisPhi x) =ᵐ[cylDomainMeas]
      pureSwirlVec W := by
    filter_upwards [compl_mem_ae_iff.mpr cylDomainMeas_cylRadius_eq_zero] with x hx
    simp only [pureSwirlVec_def, show TauCeti.PDE.cylRadius x ≠ 0 from hx, ↓reduceIte]
  exact (hW_cyl.smul hphi_m.aestronglyMeasurable).congr hae

theorem eLpNorm_pureSwirlVec {W : ℝ → ℝ}
    (hW : AEStronglyMeasurable W (volume.restrict (Ioo (0 : ℝ) 1))) (p : ℝ≥0∞) :
    eLpNorm (pureSwirlVec W) p cylDomainMeas =
      eLpNorm (fun x ↦ W (TauCeti.PDE.cylRadius x)) p cylDomainMeas := by
  have hW_cyl := aestronglyMeasurable_cylRadius_comp hW
  rw [← eLpNorm_eNorm _ (aestronglyMeasurable_pureSwirlVec hW), ← eLpNorm_eNorm _ hW_cyl]
  refine eLpNorm_congr_ae ?_
  filter_upwards [compl_mem_ae_iff.mpr cylDomainMeas_cylRadius_eq_zero] with x hx
  simp only [eNorm_eq_iff_norm_eq, Real.norm_eq_abs]
  exact norm_pureSwirlVec hx

theorem memLp_pureSwirlVec_iff {W : ℝ → ℝ}
    (hW : AEStronglyMeasurable W (volume.restrict (Ioo (0 : ℝ) 1))) {m : ℝ} (hm : 1 ≤ m) :
    MemLp (pureSwirlVec W) (ENNReal.ofReal m) cylDomainMeas ↔
      IntegrableOn (fun r ↦ r * |W r| ^ m) (Ioo (0 : ℝ) 1) volume := by
  rw [MemLp, eLpNorm_pureSwirlVec hW]
  exact memLp_cylinderSet_radial_iff hW hm

/-- For a continuous function on an open subset $U \subseteq D$ whose complement in $D$ has measure
zero, the $L^\infty(D)$ norm equals $\sup_{x \in U} \|g(x)\|$. -/
theorem eLpNorm_top_open_of_continuousOn {F : Type*} [NormedAddCommGroup F] {U : Set Vec3}
    (hU_open : IsOpen U) (hUD : U ⊆ cylinderSet) (hU_ne : U.Nonempty)
    (hcompl : cylDomainMeas (cylinderSet \ U) = 0) {g : Vec3 → F}
    (hg_cont : ContinuousOn g U) (hg_bdd : BddAbove ((fun x ↦ ‖g x‖) '' U)) :
    (eLpNorm g (∞ : ℝ≥0∞) cylDomainMeas).toReal = sSup ((fun x ↦ ‖g x‖) '' U) := by
  have hU_ae : ∀ᵐ x ∂cylDomainMeas, x ∈ U := by
    have h1 : ∀ᵐ x ∂cylDomainMeas, x ∈ cylinderSet :=
      ae_restrict_mem measurableSet_cylinderSet
    have h2 : ∀ᵐ x ∂cylDomainMeas, x ∉ cylinderSet \ U := compl_mem_ae_iff.mpr hcompl
    filter_upwards [h1, h2] with x hx1 hx2
    by_contra hxU
    exact hx2 ⟨hx1, hxU⟩
  have haes : AEStronglyMeasurable g cylDomainMeas := by
    have hgU : AEStronglyMeasurable g (volume.restrict U) :=
      hg_cont.aestronglyMeasurable hU_open.measurableSet
    have hrest : cylDomainMeas.restrict U = cylDomainMeas :=
      Measure.restrict_eq_self_of_ae_mem hU_ae
    rw [← hrest]
    exact hgU.mono_measure
      (Measure.restrict_mono_measure (show cylDomainMeas ≤ volume from Measure.restrict_le_self) U)
  let M : ℝ := sSup ((fun x ↦ ‖g x‖) '' U)
  have hM_nonneg : 0 ≤ M := by
    obtain ⟨x₀, hx₀⟩ := hU_ne
    exact (norm_nonneg (g x₀)).trans (le_csSup hg_bdd ⟨x₀, hx₀, rfl⟩)
  have hle : (eLpNorm g (∞ : ℝ≥0∞) cylDomainMeas).toReal ≤ M := by
    rw [eLpNorm_exponent_top haes]
    refine ENNReal.toReal_le_of_le_ofReal hM_nonneg (eLpNormEssSup_le_of_ae_bound ?_)
    filter_upwards [hU_ae] with x hx
    exact le_csSup hg_bdd ⟨x, hx, rfl⟩
  have hge : M ≤ (eLpNorm g (∞ : ℝ≥0∞) cylDomainMeas).toReal := by
    refine csSup_le (hU_ne.image _) ?_
    rintro _ ⟨x₀, hx₀, rfl⟩
    by_contra hlt
    push Not at hlt
    have hlt_top : eLpNorm g (∞ : ℝ≥0∞) cylDomainMeas < (∞ : ℝ≥0∞) := by
      rw [eLpNorm_exponent_top haes]
      exact (eLpNormEssSup_le_of_ae_bound
        (hU_ae.mono fun x hx ↦ le_csSup hg_bdd ⟨x, hx, rfl⟩)).trans_lt ENNReal.ofReal_lt_top
    let K : ℝ := (eLpNorm g (∞ : ℝ≥0∞) cylDomainMeas).toReal
    change K < ‖g x₀‖ at hlt
    let c : ℝ := (K + ‖g x₀‖) / 2
    have hKc : K < c := by dsimp only [c]; linarith
    have hcg : c < ‖g x₀‖ := by dsimp only [c]; linarith
    have hcont_norm : ContinuousWithinAt (fun x ↦ ‖g x‖) U x₀ :=
      continuous_norm.continuousAt.comp_continuousWithinAt (hg_cont x₀ hx₀)
    have hnhds : {x ∈ U | c < ‖g x‖} ∈ 𝓝 x₀ := by
      have h1 : U ∈ 𝓝 x₀ := hU_open.mem_nhds hx₀
      have h2 : ∀ᶠ x in 𝓝[U] x₀, c < ‖g x‖ := hcont_norm.eventually (Ioi_mem_nhds hcg)
      rw [eventually_nhdsWithin_iff] at h2
      filter_upwards [h1, h2] with x hx1 hx2
      exact ⟨hx1, hx2 hx1⟩
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hnhds
    have hball_pos : 0 < cylDomainMeas (ball x₀ r) := by
      have hsubD : ball x₀ r ⊆ cylinderSet := fun y hy ↦ hUD (hr_sub hy).1
      rw [cylDomainMeas, Measure.restrict_apply measurableSet_ball,
        inter_eq_self_of_subset_left hsubD]
      exact isOpen_ball.measure_pos volume ⟨x₀, mem_ball_self hr_pos⟩
    have hae_le : ∀ᵐ x ∂cylDomainMeas, ‖g x‖ ≤ K := by
      rw [eLpNorm_exponent_top haes] at hlt_top
      have hK_eq : (eLpNormEssSup g cylDomainMeas).toReal = K := by
        simp [K, eLpNorm_exponent_top haes]
      filter_upwards [ae_le_eLpNormEssSup (f := g) (μ := cylDomainMeas)] with x hx
      have hne : eLpNormEssSup g cylDomainMeas ≠ (∞ : ℝ≥0∞) := hlt_top.ne
      rw [← ofReal_norm, ← ENNReal.ofReal_toReal hne, hK_eq] at hx
      exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp hx
    have hzero : cylDomainMeas (ball x₀ r) = 0 := by
      refine measure_mono_null (fun x hx ↦ ?_) (ae_iff.mp hae_le)
      have hgt : c < ‖g x‖ := (hr_sub hx).2
      exact not_le.mpr (hKc.trans hgt)
    exact hball_pos.ne' hzero
  exact le_antisymm hle hge

theorem eLpNorm_top_pureSwirlVec_of_continuousOn {W : ℝ → ℝ}
    (hW_cont : ContinuousOn W (Ioo (0 : ℝ) 1))
    (hW_bdd : BddAbove ((fun r ↦ |W r|) '' Ioo (0 : ℝ) 1)) :
    (eLpNorm (pureSwirlVec W) (∞ : ℝ≥0∞) cylDomainMeas).toReal =
      sSup ((fun r ↦ |W r|) '' Ioo (0 : ℝ) 1) := by
  let U : Set Vec3 := {x ∈ cylinderSet | 0 < TauCeti.PDE.cylRadius x}
  have hU_open : IsOpen U :=
    isOpen_cylinderSet.inter (isOpen_lt continuous_const continuous_cylRadius)
  have hU_sub : U ⊆ cylinderSet := fun _ hx ↦ hx.1
  have hU_ne : U.Nonempty := ⟨WithLp.toLp 2 ![(1 / 2 : ℝ), 0, (1 / 2 : ℝ)], by
    have hz : (WithLp.toLp 2 ![(1 / 2 : ℝ), 0, (1 / 2 : ℝ)] : Vec3) 2 = 1 / 2 := rfl
    have h0 : (WithLp.toLp 2 ![(1 / 2 : ℝ), 0, (1 / 2 : ℝ)] : Vec3) 0 = 1 / 2 := rfl
    have h1 : (WithLp.toLp 2 ![(1 / 2 : ℝ), 0, (1 / 2 : ℝ)] : Vec3) 1 = 0 := rfl
    have hrad : TauCeti.PDE.cylRadius (WithLp.toLp 2 ![(1 / 2 : ℝ), 0, (1 / 2 : ℝ)]) = 1 / 2 := by
      rw [TauCeti.PDE.cylRadius_def, h0, h1, zero_pow two_ne_zero, add_zero,
        Real.sqrt_sq (by norm_num)]
    refine ⟨⟨by rw [hrad]; norm_num, by rw [hz]; norm_num, by rw [hz]; norm_num⟩,
      by rw [hrad]; norm_num⟩⟩
  have hcompl : cylDomainMeas (cylinderSet \ U) = 0 := by
    refine measure_mono_null (fun x hx ↦ ?_) cylDomainMeas_cylRadius_eq_zero
    exact le_antisymm (not_lt.mp fun hlt ↦ hx.2 ⟨hx.1, hlt⟩) (TauCeti.PDE.cylRadius_nonneg x)
  have hcont_U : ContinuousOn (fun x ↦ W (TauCeti.PDE.cylRadius x)) U :=
    fun x hx ↦ (hW_cont (TauCeti.PDE.cylRadius x) ⟨hx.2, hx.1.1⟩).comp
      continuous_cylRadius.continuousWithinAt fun y hy ↦ ⟨hy.2, hy.1.1⟩
  have himg : (fun x : Vec3 ↦ ‖W (TauCeti.PDE.cylRadius x)‖) '' U =
      (fun r ↦ |W r|) '' Ioo (0 : ℝ) 1 := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨TauCeti.PDE.cylRadius x, ⟨hx.2, hx.1.1⟩, by simp⟩
    · rintro ⟨r, hr, rfl⟩
      have hz : (WithLp.toLp 2 ![r, 0, (1 / 2 : ℝ)] : Vec3) 2 = 1 / 2 := rfl
      have hrad : TauCeti.PDE.cylRadius (WithLp.toLp 2 ![r, 0, (1 / 2 : ℝ)]) = r := by
        rw [TauCeti.PDE.cylRadius_def]
        have h0 : (WithLp.toLp 2 ![r, 0, (1 / 2 : ℝ)] : Vec3) 0 = r := rfl
        have h1 : (WithLp.toLp 2 ![r, 0, (1 / 2 : ℝ)] : Vec3) 1 = 0 := rfl
        rw [h0, h1, zero_pow two_ne_zero, add_zero, Real.sqrt_sq hr.1.le]
      refine ⟨WithLp.toLp 2 ![r, 0, (1 / 2 : ℝ)], ?_, ?_⟩
      · exact ⟨⟨by rw [hrad]; exact hr.2, by rw [hz]; norm_num, by rw [hz]; norm_num⟩,
          by rw [hrad]; exact hr.1⟩
      · dsimp only
        rw [hrad, Real.norm_eq_abs]
  have hbdd_U : BddAbove ((fun x ↦ ‖W (TauCeti.PDE.cylRadius x)‖) '' U) := by
    rwa [himg]
  have hW_aes : AEStronglyMeasurable W (volume.restrict (Ioo (0 : ℝ) 1)) :=
    hW_cont.aestronglyMeasurable measurableSet_Ioo
  rw [eLpNorm_pureSwirlVec hW_aes (∞ : ℝ≥0∞),
    eLpNorm_top_open_of_continuousOn hU_open hU_sub hU_ne hcompl hcont_U hbdd_U, himg]

/-! ### 3. Mixed boundary conditions and classical Navier–Stokes / Stokes on `D` -/

/-- Symmetric strain operator $(\nabla v + \nabla v^{\mathsf T}) n$ at $x \in \mathbb{R}^3$. -/
def symmStrainApply (v : Vec3 → Vec3) (x n : Vec3) : Vec3 :=
  fderiv ℝ v x n + ContinuousLinearMap.adjoint (fderiv ℝ v x) n

theorem symmStrainApply_def (v : Vec3 → Vec3) (x n : Vec3) :
    symmStrainApply v x n = fderiv ℝ v x n + ContinuousLinearMap.adjoint (fderiv ℝ v x) n := rfl

/-- Free-slip (zero normal velocity and zero tangential stress) condition on $\Gamma_H$:
$v \cdot n = 0$ and $((\nabla v + \nabla v^{\mathsf T})n)_\tau = 0$ on $\Gamma_H$. -/
def SatisfiesHorizontalFreeSlip (v : Vec3 → Vec3) : Prop :=
  ∀ x ∈ horizontalBoundary,
    DifferentiableAt ℝ v x ∧
    ⟪v x, horizontalNormal x⟫_ℝ = 0 ∧
    ∀ τ : Vec3, ⟪τ, horizontalNormal x⟫_ℝ = 0 →
      ⟪symmStrainApply v x (horizontalNormal x), τ⟫_ℝ = 0

/-- Full mixed boundary conditions `\eqref{eq:boundary}`: no-slip $v = 0$ on $\Gamma_V$ and
free-slip on $\Gamma_H$. -/
def SatisfiesCylinderBoundary (v : Vec3 → Vec3) : Prop :=
  (∀ x ∈ verticalBoundary, v x = 0) ∧ SatisfiesHorizontalFreeSlip v

/-- On $\Gamma_H$, the free-slip condition for a vector field differentiable near $\Gamma_H$
reduces to $v_3 = 0$ and $\partial_{x_3} v_1 = \partial_{x_3} v_2 = 0$. -/
theorem satisfiesHorizontalFreeSlip_iff_derivZ {v : Vec3 → Vec3} {U : Set Vec3}
    (hU : IsOpen U) (hHU : horizontalBoundary ⊆ U) (hv : DifferentiableOn ℝ v U) :
    SatisfiesHorizontalFreeSlip v ↔
      ∀ x ∈ horizontalBoundary,
        v x 2 = 0 ∧
        fderiv ℝ (fun y ↦ v y 0) x TauCeti.PDE.cylBasisZ = 0 ∧
        fderiv ℝ (fun y ↦ v y 1) x TauCeti.PDE.cylBasisZ = 0 := by
  have hinner2 (w : Vec3) : ⟪w, TauCeti.PDE.cylBasisZ⟫_ℝ = w 2 := by
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp [TauCeti.PDE.cylBasisZ_zero, TauCeti.PDE.cylBasisZ_one, TauCeti.PDE.cylBasisZ_two]
  have hnorm_v (x : Vec3) (w : Vec3) : ⟪w, horizontalNormal x⟫_ℝ = 0 ↔ w 2 = 0 := by
    dsimp only [horizontalNormal]
    split_ifs
    · rw [inner_neg_right, hinner2, neg_eq_zero]
    · rw [hinner2]
  have hfderiv_comp (x : Vec3) (hx : x ∈ horizontalBoundary) (i : Fin 3) (u : Vec3) :
      fderiv ℝ (fun y ↦ v y i) x u = fderiv ℝ v x u i := by
    have hproj := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp x
      (hv.differentiableAt (hU.mem_nhds (hHU hx))).hasFDerivAt
    exact congrArg (fun L : Vec3 →L[ℝ] ℝ ↦ L u) hproj.fderiv
  have hvan_tang (x : Vec3) (hx : x ∈ horizontalBoundary)
      (h2 : ∀ y ∈ horizontalBoundary, v y 2 = 0) (j : Fin 3) (hj : j ≠ 2) :
      fderiv ℝ (fun y ↦ v y 2) x (single j (1 : ℝ)) = 0 := by
    have hev : (fun t : ℝ ↦ v (x + t • single j (1 : ℝ)) 2) =ᶠ[𝓝 0] fun _ ↦ (0 : ℝ) := by
      have hrad_lt : TauCeti.PDE.cylRadius x < 1 := hx.1
      have hcont_r :
          ContinuousAt (fun t : ℝ ↦ TauCeti.PDE.cylRadius (x + t • single j (1 : ℝ))) 0 :=
        continuous_cylRadius.continuousAt.comp (continuousAt_const.add
          (continuousAt_id.smul continuousAt_const))
      have h0_lt : (fun t : ℝ ↦ TauCeti.PDE.cylRadius (x + t • single j (1 : ℝ))) 0 < 1 := by
        simpa using hrad_lt
      have hev_r : ∀ᶠ t in 𝓝 (0 : ℝ),
          TauCeti.PDE.cylRadius (x + t • single j (1 : ℝ)) < 1 :=
        hcont_r.eventually (Iio_mem_nhds h0_lt)
      filter_upwards [hev_r] with t ht
      have hcoord2 : (x + t • single j (1 : ℝ)) 2 = x 2 := by
        simp [hj.symm]
      have hmem : x + t • single j (1 : ℝ) ∈ horizontalBoundary :=
        ⟨ht, by rw [hcoord2]; exact hx.2⟩
      exact h2 _ hmem
    have harg : HasDerivAt (fun t : ℝ ↦ x + t • single j (1 : ℝ)) (single j (1 : ℝ)) 0 := by
      have hid : HasDerivAt (fun t : ℝ ↦ t) 1 (0 : ℝ) := hasDerivAt_id 0
      simpa using (hasDerivAt_const (0 : ℝ) x).fun_add (hid.smul_const (single j (1 : ℝ)))
    have hfx : HasFDerivAt v (fderiv ℝ v x) (x + (0 : ℝ) • single j (1 : ℝ)) := by
      simpa using (hv.differentiableAt (hU.mem_nhds (hHU hx))).hasFDerivAt
    have hcomp := hfx.comp_hasDerivAt 0 harg
    have hdrv := ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.comp_hasDerivAt 0
      hcomp)
    have hd_zero := hev.deriv_eq
    rw [deriv_const] at hd_zero
    have hderiv_val : deriv (fun t : ℝ ↦ v (x + t • single j (1 : ℝ)) 2) 0 =
        fderiv ℝ (fun y ↦ v y 2) x (single j (1 : ℝ)) := by
      simpa [Function.comp_def, hfderiv_comp x hx 2 (single j (1 : ℝ))] using hdrv.deriv
    linarith
  constructor
  · intro h x hx
    have h2 : ∀ y ∈ horizontalBoundary, v y 2 = 0 := fun y hy ↦
      (hnorm_v y (v y)).mp (h y hy).2.1
    have hdx0 := hvan_tang x hx h2 0 (by decide)
    have hdx1 := hvan_tang x hx h2 1 (by decide)
    have hstrain (j : Fin 3) (hj : j ≠ 2) :
        fderiv ℝ (fun y ↦ v y j) x TauCeti.PDE.cylBasisZ +
          fderiv ℝ (fun y ↦ v y 2) x (single j (1 : ℝ)) = 0 := by
      have hτ : ⟪single j (1 : ℝ), horizontalNormal x⟫_ℝ = 0 :=
        (hnorm_v x (single j (1 : ℝ))).mpr (by simp [hj.symm])
      have hzero := (h x hx).2.2 (single j (1 : ℝ)) hτ
      rw [symmStrainApply_def, inner_add_left, ContinuousLinearMap.adjoint_inner_left] at hzero
      have hsign : ∀ w : Vec3, ⟪w, single j (1 : ℝ)⟫_ℝ = w j := fun w ↦ by
        rw [PiLp.inner_apply, Fin.sum_univ_three]
        fin_cases j <;> simp
      dsimp only [horizontalNormal] at hzero
      split_ifs at hzero
      · rw [map_neg, inner_neg_left, inner_neg_left, hsign, real_inner_comm, hinner2,
          ← hfderiv_comp x hx j, ← hfderiv_comp x hx 2] at hzero
        linarith
      · rw [hsign, real_inner_comm, hinner2, ← hfderiv_comp x hx j,
          ← hfderiv_comp x hx 2] at hzero
        linarith
    exact ⟨h2 x hx, by linarith [hstrain 0 (by decide)], by linarith [hstrain 1 (by decide)]⟩
  · intro h x hx
    have hdiff := hv.differentiableAt (hU.mem_nhds (hHU hx))
    have h2 : ∀ y ∈ horizontalBoundary, v y 2 = 0 := fun y hy ↦ (h y hy).1
    have hdx0 := hvan_tang x hx h2 0 (by decide)
    have hdx1 := hvan_tang x hx h2 1 (by decide)
    refine ⟨hdiff, (hnorm_v x (v x)).mpr (h x hx).1, fun τ hτ ↦ ?_⟩
    have hτ2 : τ 2 = 0 := (hnorm_v x τ).mp hτ
    have hτ_rep : τ = τ 0 • single 0 (1 : ℝ) + τ 1 • single 1 (1 : ℝ) := by
      ext i
      fin_cases i <;> simp [hτ2]
    rw [symmStrainApply_def, inner_add_left, ContinuousLinearMap.adjoint_inner_left, hτ_rep]
    have hterm (j : Fin 3) (_hj : j ≠ 2)
        (hdz : fderiv ℝ (fun y ↦ v y j) x TauCeti.PDE.cylBasisZ = 0)
        (hdy : fderiv ℝ (fun y ↦ v y 2) x (single j (1 : ℝ)) = 0) :
        ⟪fderiv ℝ v x TauCeti.PDE.cylBasisZ, single j (1 : ℝ)⟫_ℝ +
          ⟪TauCeti.PDE.cylBasisZ, fderiv ℝ v x (single j (1 : ℝ))⟫_ℝ = 0 := by
      have hsign : ∀ w : Vec3, ⟪w, single j (1 : ℝ)⟫_ℝ = w j := fun w ↦ by
        rw [PiLp.inner_apply, Fin.sum_univ_three]
        fin_cases j <;> simp
      rw [hsign, real_inner_comm, hinner2, ← hfderiv_comp x hx j, ← hfderiv_comp x hx 2, hdz,
        hdy, add_zero]
    have h0 := hterm 0 (by decide) (h x hx).2.1 hdx0
    have h1 := hterm 1 (by decide) (h x hx).2.2 hdx1
    dsimp only [horizontalNormal]
    split_ifs
    · simp only [map_neg, map_add, map_smul, inner_neg_left, inner_add_right, inner_smul_right]
      linear_combination -(τ 0) * h0 - τ 1 * h1
    · simp only [map_add, map_smul, inner_add_right, inner_smul_right]
      linear_combination τ 0 * h0 + τ 1 * h1

/-- Classical Navier–Stokes system `\eqref{eq:NS}`–`\eqref{eq:boundary}` on $D \times I$. -/
def IsClassicalNSOnCylinder (I : Set ℝ) (f v : Spacetime3 → Vec3) (P : Spacetime3 → ℝ) : Prop :=
  TauCeti.PDE.IsClassicalNavierStokesOn 1 (fun p : ℝ × Vec3 ↦ f (p.2, p.1)) I cylinderSet
    (fun p ↦ v (p.2, p.1)) (fun p ↦ P (p.2, p.1)) ∧
  ∀ t ∈ I, SatisfiesCylinderBoundary (fun x ↦ v (x, t))

/-- Classical Stokes system (`\eqref{eq:NS}` without the nonlinear convection term) together with
boundary conditions `\eqref{eq:boundary}` on $D \times I$. -/
def IsClassicalStokesOnCylinder (I : Set ℝ) (f v : Spacetime3 → Vec3) (Q : Spacetime3 → ℝ) : Prop :=
  (∀ t ∈ I,
    ContDiffOn ℝ 2 (fun x ↦ v (x, t)) cylinderSet ∧
    TauCeti.PDE.IsClassicalDivergenceFreeOn cylinderSet (fun x ↦ v (x, t)) ∧
    DifferentiableOn ℝ (fun x ↦ Q (x, t)) cylinderSet ∧
    ∀ x ∈ cylinderSet,
      DifferentiableAt ℝ (fun s ↦ v (x, s)) t ∧
      deriv (fun s ↦ v (x, s)) t - Δ (fun y ↦ v (y, t)) x + ∇ (fun y ↦ Q (y, t)) x = f (x, t)) ∧
  ∀ t ∈ I, SatisfiesCylinderBoundary (fun x ↦ v (x, t))

/-! ### 4. Pure-swirl calculus and Navier–Stokes / Stokes reduction -/

/-- Exact integrand $W(\ell)^2/\ell$ (extended by $0$ at $\ell = 0$) defining the radial
pressure $P(r) = \int_0^r \ell^{-1} W(\ell)^2\,d\ell$. -/
def pureSwirlIntegrand (W : ℝ → ℝ) (ℓ : ℝ) : ℝ :=
  if ℓ = 0 then 0 else W ℓ ^ 2 / ℓ

theorem pureSwirlIntegrand_def (W : ℝ → ℝ) (ℓ : ℝ) :
    pureSwirlIntegrand W ℓ = if ℓ = 0 then 0 else W ℓ ^ 2 / ℓ := rfl

/-- Radial pressure `\eqref{eq:pressure}` balancing centrifugal acceleration:
$P(r) = \int_0^r \ell^{-1} W(\ell)^2\,d\ell$. -/
def pureSwirlPressure (W : ℝ → ℝ) (r : ℝ) : ℝ :=
  ∫ ℓ in (0 : ℝ)..r, pureSwirlIntegrand W ℓ

theorem pureSwirlPressure_def (W : ℝ → ℝ) (r : ℝ) :
    pureSwirlPressure W r = ∫ ℓ in (0 : ℝ)..r, pureSwirlIntegrand W ℓ := rfl

/-- Off-axis divergence-freeness of any pure-swirl vector field `pureSwirlVec W` ($W$ arbitrary
away from the axis). -/
theorem pointwiseDiv_pureSwirlVec_eq_zero {W : ℝ → ℝ} {x : Vec3}
    (hr : TauCeti.PDE.cylRadius x ≠ 0) (hW : DifferentiableAt ℝ W (TauCeti.PDE.cylRadius x)) :
    TauCeti.PDE.pointwiseDiv (pureSwirlVec W) x = 0 := by
  have hev : pureSwirlVec W =ᶠ[𝓝 x]
      TauCeti.PDE.axisymmetricVecField (fun _ ↦ 0) (fun q ↦ W q.1) (fun _ ↦ 0) :=
    Filter.eventually_of_mem ((continuous_cylRadius.continuousAt.eventually_ne hr)) fun y hy ↦
      pureSwirlVec_eq_axisymmetricVecField hy
  have hW_q : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ W q.1) (TauCeti.PDE.cylCoords x) :=
    hW.comp (TauCeti.PDE.cylCoords x) differentiableAt_fst
  rw [TauCeti.PDE.pointwiseDiv_apply, hev.fderiv_eq, ← TauCeti.PDE.pointwiseDiv_apply,
    TauCeti.PDE.pointwiseDiv_axisymmetricVecField hr (differentiableAt_const (0 : ℝ))
      hW_q (differentiableAt_const (0 : ℝ))]
  simp [TauCeti.PDE.partialRho_def, TauCeti.PDE.partialZ_def]

/-- Off-axis directional convection of a pure-swirl field:
$(v \cdot \nabla) v = -(W(r)^2 / r)\,e_r$. -/
theorem directionalConvection_pureSwirlVec {W : ℝ → ℝ} {x : Vec3}
    (hr : TauCeti.PDE.cylRadius x ≠ 0) (hW : DifferentiableAt ℝ W (TauCeti.PDE.cylRadius x)) :
    TauCeti.PDE.directionalConvection (pureSwirlVec W) (pureSwirlVec W) x =
      -(W (TauCeti.PDE.cylRadius x) ^ 2 / TauCeti.PDE.cylRadius x) • TauCeti.PDE.cylBasisRho x := by
  have hev : pureSwirlVec W =ᶠ[𝓝 x]
      TauCeti.PDE.axisymmetricVecField (fun _ ↦ 0) (fun q ↦ W q.1) (fun _ ↦ 0) :=
    Filter.eventually_of_mem ((continuous_cylRadius.continuousAt.eventually_ne hr)) fun y hy ↦
      pureSwirlVec_eq_axisymmetricVecField hy
  have hv_eq : pureSwirlVec W x =
      TauCeti.PDE.axisymmetricVecField (fun _ ↦ 0) (fun q ↦ W q.1) (fun _ ↦ 0) x :=
    pureSwirlVec_eq_axisymmetricVecField hr
  have hW_q : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ W q.1) (TauCeti.PDE.cylCoords x) :=
    hW.comp (TauCeti.PDE.cylCoords x) differentiableAt_fst
  rw [TauCeti.PDE.directionalConvection_apply, hev.fderiv_eq, hv_eq,
    ← TauCeti.PDE.directionalConvection_apply,
    TauCeti.PDE.directionalConvection_axisymmetricVecField hr (differentiableAt_const (0 : ℝ))
      hW_q (differentiableAt_const (0 : ℝ))]
  simp [TauCeti.PDE.cylCoords_apply, neg_smul]

/-- Exact squared Hilbert–Schmidt gradient norm `\eqref{eq:grad-swirl}` of a pure-swirl field off
the symmetry axis: $|\nabla v(x)|_{\mathrm{HS}}^2 = |W'(r)|^2 + |W(r)|^2 / r^2$. -/
theorem velGradNormSq_pureSwirlVec {W : ℝ → ℝ} {x : Vec3}
    (hr : TauCeti.PDE.cylRadius x ≠ 0) (hW : DifferentiableAt ℝ W (TauCeti.PDE.cylRadius x)) :
    velGradNormSq (fun i j ↦ ∇ (fun y ↦ pureSwirlVec W y i) x j) =
      deriv W (TauCeti.PDE.cylRadius x) ^ 2 +
        W (TauCeti.PDE.cylRadius x) ^ 2 / TauCeti.PDE.cylRadius x ^ 2 := by
  have hev : pureSwirlVec W =ᶠ[𝓝 x]
      TauCeti.PDE.axisymmetricVecField (fun _ ↦ 0) (fun q ↦ W q.1) (fun _ ↦ 0) :=
    Filter.eventually_of_mem ((continuous_cylRadius.continuousAt.eventually_ne hr)) fun y hy ↦
      pureSwirlVec_eq_axisymmetricVecField hy
  have hW_q : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ W q.1) (TauCeti.PDE.cylCoords x) :=
    hW.comp (TauCeti.PDE.cylCoords x) differentiableAt_fst
  have hdiff : DifferentiableAt ℝ (pureSwirlVec W) x :=
    (TauCeti.PDE.differentiableAt_axisymmetricVecField hr (differentiableAt_const (0 : ℝ))
      hW_q (differentiableAt_const (0 : ℝ))).congr_of_eventuallyEq hev
  have hcoord (i j : Fin 3) :
      ∇ (fun y ↦ pureSwirlVec W y i) x j = fderiv ℝ (pureSwirlVec W) x (single j 1) i := by
    have hfd_i : HasFDerivAt (fun y ↦ pureSwirlVec W y i)
        ((EuclideanSpace.proj (𝕜 := ℝ) i).comp (fderiv ℝ (pureSwirlVec W) x)) x :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp x hdiff.hasFDerivAt
    rw [gradient, hfd_i.fderiv]
    have hdual : ⟪((toDual ℝ Vec3).symm
        ((EuclideanSpace.proj (𝕜 := ℝ) i).comp (fderiv ℝ (pureSwirlVec W) x))), single j 1⟫_ℝ =
        fderiv ℝ (pureSwirlVec W) x (single j 1) i := by
      rw [toDual_symm_apply]
      rfl
    have hdual2 : ⟪((toDual ℝ Vec3).symm
        ((EuclideanSpace.proj (𝕜 := ℝ) i).comp (fderiv ℝ (pureSwirlVec W) x))), single j 1⟫_ℝ =
        ((toDual ℝ Vec3).symm
          ((EuclideanSpace.proj (𝕜 := ℝ) i).comp (fderiv ℝ (pureSwirlVec W) x))) j := by
      rw [PiLp.inner_apply, Fin.sum_univ_three]
      fin_cases j <;> simp
    linarith
  simp_rw [velGradNormSq_apply, hcoord]
  rw [Finset.sum_comm]
  have hnorm_col (j : Fin 3) :
      ∑ i : Fin 3, (fderiv ℝ (pureSwirlVec W) x (single j 1) i) ^ 2 =
        ‖fderiv ℝ (pureSwirlVec W) x (single j 1)‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Real.norm_eq_abs, sq_abs]
  simp_rw [hnorm_col]
  have hderiv_apply (v : Vec3) :
      fderiv ℝ (pureSwirlVec W) x v =
        (-(W (TauCeti.PDE.cylRadius x) / TauCeti.PDE.cylRadius x) *
            ⟪TauCeti.PDE.cylBasisPhi x, v⟫_ℝ) • TauCeti.PDE.cylBasisRho x +
        (deriv W (TauCeti.PDE.cylRadius x) *
            ⟪TauCeti.PDE.cylBasisRho x, v⟫_ℝ) • TauCeti.PDE.cylBasisPhi x := by
    rw [hev.fderiv_eq,
      TauCeti.PDE.fderiv_axisymmetricVecField_apply hr (differentiableAt_const (0 : ℝ))
        hW_q (differentiableAt_const (0 : ℝ))]
    simp only [TauCeti.PDE.partialRho_def, TauCeti.PDE.partialZ_def,
      deriv_const', zero_mul, zero_sub, zero_div, add_zero, zero_smul,
      TauCeti.PDE.cylCoords_apply]
    ring_nf
  have hcol_norm (j : Fin 3) :
      ‖fderiv ℝ (pureSwirlVec W) x (single j 1)‖ ^ 2 =
        (W (TauCeti.PDE.cylRadius x) / TauCeti.PDE.cylRadius x) ^ 2 *
            (TauCeti.PDE.cylBasisPhi x j) ^ 2 +
          deriv W (TauCeti.PDE.cylRadius x) ^ 2 *
            (TauCeti.PDE.cylBasisRho x j) ^ 2 := by
    rw [hderiv_apply, ← real_inner_self_eq_norm_sq]
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real]
    rw [TauCeti.PDE.inner_cylBasisRho_self hr, TauCeti.PDE.inner_cylBasisPhi_self hr,
      TauCeti.PDE.inner_cylBasisRho_phi, show ⟪TauCeti.PDE.cylBasisPhi x,
        TauCeti.PDE.cylBasisRho x⟫_ℝ = 0 by rw [real_inner_comm, TauCeti.PDE.inner_cylBasisRho_phi]]
    have hj_phi : ⟪TauCeti.PDE.cylBasisPhi x, single j 1⟫_ℝ = TauCeti.PDE.cylBasisPhi x j := by
      rw [PiLp.inner_apply, Fin.sum_univ_three]
      fin_cases j <;> simp
    have hj_rho : ⟪TauCeti.PDE.cylBasisRho x, single j 1⟫_ℝ = TauCeti.PDE.cylBasisRho x j := by
      rw [PiLp.inner_apply, Fin.sum_univ_three]
      fin_cases j <;> simp
    rw [hj_phi, hj_rho]
    ring
  simp_rw [hcol_norm, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hphi_sum : ∑ j : Fin 3, (TauCeti.PDE.cylBasisPhi x j) ^ 2 = 1 := by
    have hsq := congrArg (· ^ 2) (TauCeti.PDE.norm_cylBasisPhi hr)
    rw [EuclideanSpace.norm_sq_eq] at hsq
    simpa [Real.norm_eq_abs, sq_abs] using hsq
  have hrho_sum : ∑ j : Fin 3, (TauCeti.PDE.cylBasisRho x j) ^ 2 = 1 := by
    have hsq := congrArg (· ^ 2) (TauCeti.PDE.norm_cylBasisRho hr)
    rw [EuclideanSpace.norm_sq_eq] at hsq
    simpa [Real.norm_eq_abs, sq_abs] using hsq
  rw [hphi_sum, hrho_sum, mul_one, mul_one, div_pow, add_comm]

/-- Off-axis Laplacian of a pure-swirl vector field:
$\Delta(W(r)e_\theta) = \bigl(W''(r) + r^{-1} W'(r) - r^{-2} W(r)\bigr) e_\theta$. -/
theorem laplacian_pureSwirlVec {W : ℝ → ℝ} {x : Vec3}
    (hr : TauCeti.PDE.cylRadius x ≠ 0) (hW : ContDiffAt ℝ 2 W (TauCeti.PDE.cylRadius x)) :
    Δ (pureSwirlVec W) x =
      (deriv (deriv W) (TauCeti.PDE.cylRadius x) +
        deriv W (TauCeti.PDE.cylRadius x) / TauCeti.PDE.cylRadius x -
        W (TauCeti.PDE.cylRadius x) / TauCeti.PDE.cylRadius x ^ 2) •
        TauCeti.PDE.cylBasisPhi x := by
  let ψ : ℝ → ℝ := fun r ↦ W r / r
  let L : Vec3 →L[ℝ] (Fin 3 → ℝ) :=
    ContinuousLinearMap.pi fun i : Fin 3 ↦ match i with
      | 0 => -(EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3))
      | 1 => EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)
      | 2 => 0
  let M : Vec3 →L[ℝ] Vec3 :=
    ((WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearEquiv :
      (Fin 3 → ℝ) →L[ℝ] Vec3).comp L
  let lin : Vec3 → Vec3 := fun y ↦ WithLp.toLp 2 ![-y 1, y 0, 0]
  have hlin_eq : lin = ⇑M := by
    ext y i
    fin_cases i <;> simp [lin, M, L]
  have hev : pureSwirlVec W =ᶠ[𝓝 x] fun y ↦ ψ (TauCeti.PDE.cylRadius y) • lin y := by
    filter_upwards [continuous_cylRadius.continuousAt.eventually_ne hr] with y hy
    ext i
    rw [pureSwirlVec_def, ite_eq_right hy]
    fin_cases i <;> simp [ψ, lin, div_eq_mul_inv] <;> ring
  have hψ_cd : ContDiffAt ℝ 2 ψ (TauCeti.PDE.cylRadius x) :=
    hW.div contDiffAt_id hr
  have hU_cd : ContDiffAt ℝ 2 (fun q : ℝ × ℝ ↦ ψ q.1) (TauCeti.PDE.cylCoords x) :=
    hψ_cd.comp (TauCeti.PDE.cylCoords x) contDiffAt_fst
  have hax_cd : ContDiffAt ℝ 2 (fun y ↦ ψ (TauCeti.PDE.cylRadius y)) x :=
    hU_cd.comp x ((TauCeti.PDE.contDiffAt_cylCoords hr).of_le (by simp))
  have hlin_cd : ContDiffAt ℝ 2 lin x := by
    rw [hlin_eq]
    exact (M.contDiff (n := 2)).contDiffAt
  have hΔ_lin : Δ lin x = 0 := by
    rw [hlin_eq, TauCeti.laplacian_eq_traceL,
      show fderiv ℝ (⇑M) = fun _ ↦ M from funext fun _ ↦ M.fderiv,
      fderiv_fun_const, Pi.zero_apply, map_zero]
  have hlap_ax : Δ (fun y ↦ ψ (TauCeti.PDE.cylRadius y)) x =
      deriv (deriv ψ) (TauCeti.PDE.cylRadius x) +
        deriv ψ (TauCeti.PDE.cylRadius x) / TauCeti.PDE.cylRadius x := by
    have hbridge := TauCeti.PDE.laplacian_axisymmetricScalarField (U := fun q : ℝ × ℝ ↦ ψ q.1)
      hr hU_cd
    have heq_f : TauCeti.PDE.axisymmetricScalarField (fun q : ℝ × ℝ ↦ ψ q.1) =
        fun y ↦ ψ (TauCeti.PDE.cylRadius y) := rfl
    rw [heq_f] at hbridge
    rw [hbridge, TauCeti.PDE.axisymmetricLaplacian_def]
    have hpR : TauCeti.PDE.partialRho (fun q : ℝ × ℝ ↦ ψ q.1) = fun q ↦ deriv ψ q.1 := by
      ext q; simp [TauCeti.PDE.partialRho_def]
    have hpZ : TauCeti.PDE.partialZ (fun q : ℝ × ℝ ↦ ψ q.1) = 0 := by
      ext q; simp [TauCeti.PDE.partialZ_def]
    have hpRR : TauCeti.PDE.partialRho (TauCeti.PDE.partialRho (fun q : ℝ × ℝ ↦ ψ q.1))
        (TauCeti.PDE.cylCoords x) = deriv (deriv ψ) (TauCeti.PDE.cylRadius x) := by
      rw [hpR, TauCeti.PDE.partialRho_def, TauCeti.PDE.cylCoords_apply]
    have hpZZ : TauCeti.PDE.partialZ (TauCeti.PDE.partialZ (fun q : ℝ × ℝ ↦ ψ q.1))
        (TauCeti.PDE.cylCoords x) = 0 := by
      rw [hpZ, TauCeti.PDE.partialZ_def]
      simp
    rw [hpRR, hpR, hpZZ, TauCeti.PDE.cylCoords_apply, add_zero]
  have hgrad_ax : ∇ (fun y ↦ ψ (TauCeti.PDE.cylRadius y)) x =
      deriv ψ (TauCeti.PDE.cylRadius x) • TauCeti.PDE.cylBasisRho x := by
    have hg := TauCeti.PDE.gradient_axisymmetricScalarField (f := fun q : ℝ × ℝ ↦ ψ q.1)
      hr (hU_cd.differentiableAt (by norm_num))
    have heq_f : TauCeti.PDE.axisymmetricScalarField (fun q : ℝ × ℝ ↦ ψ q.1) =
        fun y ↦ ψ (TauCeti.PDE.cylRadius y) := rfl
    rw [heq_f] at hg
    rw [hg]
    have hpR : TauCeti.PDE.partialRho (fun q : ℝ × ℝ ↦ ψ q.1) (TauCeti.PDE.cylCoords x) =
        deriv ψ (TauCeti.PDE.cylRadius x) := by
      simp [TauCeti.PDE.partialRho_def, TauCeti.PDE.cylCoords_apply]
    have hpZ : TauCeti.PDE.partialZ (fun q : ℝ × ℝ ↦ ψ q.1) (TauCeti.PDE.cylCoords x) = 0 := by
      simp [TauCeti.PDE.partialZ_def]
    rw [hpR, hpZ, zero_smul, add_zero]
  have hlin_grad : fderiv ℝ lin x (TauCeti.PDE.cylBasisRho x) = TauCeti.PDE.cylBasisPhi x := by
    rw [hlin_eq, ContinuousLinearMap.fderiv]
    ext i
    fin_cases i <;> simp [M, L, div_eq_mul_inv]
  have hd_lin : fderiv ℝ lin x (∇ (fun y ↦ ψ (TauCeti.PDE.cylRadius y)) x) =
      deriv ψ (TauCeti.PDE.cylRadius x) • TauCeti.PDE.cylBasisPhi x := by
    rw [hgrad_ax, map_smul, hlin_grad]
  have hlin_phi : lin x = TauCeti.PDE.cylRadius x • TauCeti.PDE.cylBasisPhi x := by
    ext i
    fin_cases i <;> simp [lin] <;> field_simp [hr]
  rw [(laplacian_congr_nhds hev).eq_of_nhds,
    hax_cd.laplacian_fun_smul hlin_cd, hΔ_lin, smul_zero, zero_add, hlap_ax, hd_lin, hlin_phi]
  have hψ1 : deriv ψ (TauCeti.PDE.cylRadius x) =
      deriv W (TauCeti.PDE.cylRadius x) / TauCeti.PDE.cylRadius x -
        W (TauCeti.PDE.cylRadius x) / TauCeti.PDE.cylRadius x ^ 2 := by
    have hdW : HasDerivAt W (deriv W (TauCeti.PDE.cylRadius x)) (TauCeti.PDE.cylRadius x) :=
      (hW.differentiableAt (by norm_num)).hasDerivAt
    have hid : HasDerivAt (fun y : ℝ ↦ y) 1 (TauCeti.PDE.cylRadius x) :=
      hasDerivAt_id (TauCeti.PDE.cylRadius x)
    have hd : HasDerivAt ψ
        ((deriv W (TauCeti.PDE.cylRadius x) * TauCeti.PDE.cylRadius x -
          W (TauCeti.PDE.cylRadius x) * 1) / TauCeti.PDE.cylRadius x ^ 2)
        (TauCeti.PDE.cylRadius x) :=
      hdW.fun_div hid hr
    rw [hd.deriv]
    field_simp [hr]
  have hψ2 : deriv (deriv ψ) (TauCeti.PDE.cylRadius x) =
      deriv (deriv W) (TauCeti.PDE.cylRadius x) / TauCeti.PDE.cylRadius x -
        2 * deriv W (TauCeti.PDE.cylRadius x) / TauCeti.PDE.cylRadius x ^ 2 +
        2 * W (TauCeti.PDE.cylRadius x) / TauCeti.PDE.cylRadius x ^ 3 := by
    have hev_d : deriv ψ =ᶠ[𝓝 (TauCeti.PDE.cylRadius x)]
        fun r ↦ deriv W r / r - W r / r ^ 2 := by
      filter_upwards [hW.eventually (by simp : (2 : ℕ∞ω) ≠ (∞ : ℕ∞ω)),
        Ioi_mem_nhds ((TauCeti.PDE.cylRadius_ne_zero_iff x).mp hr)] with r hrW hr0
      have hr0_pos : 0 < r := hr0
      have hdW_r : HasDerivAt W (deriv W r) r := (hrW.differentiableAt (by norm_num)).hasDerivAt
      have hid_r : HasDerivAt (fun y : ℝ ↦ y) 1 r := hasDerivAt_id r
      have hd : HasDerivAt ψ ((deriv W r * r - W r * 1) / r ^ 2) r :=
        hdW_r.fun_div hid_r hr0_pos.ne'
      rw [hd.deriv]
      field_simp [hr0_pos.ne']
    have hdW : HasDerivAt W (deriv W (TauCeti.PDE.cylRadius x)) (TauCeti.PDE.cylRadius x) :=
      (hW.differentiableAt (by norm_num)).hasDerivAt
    have hdW' : DifferentiableAt ℝ (fderiv ℝ W) (TauCeti.PDE.cylRadius x) :=
      (hW.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have hdiff_dW : DifferentiableAt ℝ (deriv W) (TauCeti.PDE.cylRadius x) :=
      (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).differentiableAt.comp _ hdW'
    have hdW_r : HasDerivAt (deriv W) (deriv (deriv W) (TauCeti.PDE.cylRadius x))
        (TauCeti.PDE.cylRadius x) := hdiff_dW.hasDerivAt
    have hid_x : HasDerivAt (fun y : ℝ ↦ y) 1 (TauCeti.PDE.cylRadius x) :=
      hasDerivAt_id (TauCeti.PDE.cylRadius x)
    have hd1 : HasDerivAt (fun r ↦ deriv W r / r)
        ((deriv (deriv W) (TauCeti.PDE.cylRadius x) * TauCeti.PDE.cylRadius x -
          deriv W (TauCeti.PDE.cylRadius x) * 1) / TauCeti.PDE.cylRadius x ^ 2)
        (TauCeti.PDE.cylRadius x) :=
      hdW_r.fun_div hid_x hr
    have hd2 : HasDerivAt (fun r ↦ W r / r ^ 2)
        ((deriv W (TauCeti.PDE.cylRadius x) * TauCeti.PDE.cylRadius x ^ 2 -
          W (TauCeti.PDE.cylRadius x) * (2 * TauCeti.PDE.cylRadius x ^ 1)) /
          (TauCeti.PDE.cylRadius x ^ 2) ^ 2)
        (TauCeti.PDE.cylRadius x) :=
      hdW.fun_div (hasDerivAt_pow 2 _) (pow_ne_zero 2 hr)
    rw [hev_d.deriv_eq, (hd1.fun_sub hd2).deriv]
    field_simp [hr]
    ring
  simp_rw [smul_smul]
  rw [← add_smul]
  congr 1
  rw [hψ2, hψ1]
  field_simp [hr]
  ring

private lemma gradient_radial_eq_zero_of_cylRadius_eq_zero {p : ℝ → ℝ} {x : Vec3}
    (hx : TauCeti.PDE.cylRadius x = 0)
    (hp : DifferentiableAt ℝ (fun y ↦ p (TauCeti.PDE.cylRadius y)) x) :
    ∇ (fun y ↦ p (TauCeti.PDE.cylRadius y)) x = 0 := by
  have hx0 : x 0 = 0 ∧ x 1 = 0 := by
    by_contra h
    push Not at h
    have hpos : 0 < TauCeti.PDE.cylRadius x :=
      (TauCeti.PDE.cylRadius_pos_iff x).mpr (by tauto)
    linarith
  have hcomp (i : Fin 3) : ∇ (fun y ↦ p (TauCeti.PDE.cylRadius y)) x i = 0 := by
    have hi : ∇ (fun y ↦ p (TauCeti.PDE.cylRadius y)) x i =
        ⟪∇ (fun y ↦ p (TauCeti.PDE.cylRadius y)) x, single i (1 : ℝ)⟫_ℝ := by
      rw [PiLp.inner_apply, Fin.sum_univ_three]
      fin_cases i <;> simp
    rw [hi, inner_gradient_left]
    have hline : HasDerivAt (fun s : ℝ ↦ p (TauCeti.PDE.cylRadius (x + s • single i (1 : ℝ))))
        (fderiv ℝ (fun y ↦ p (TauCeti.PDE.cylRadius y)) x (single i (1 : ℝ))) 0 := by
      have hid : HasDerivAt (fun s : ℝ ↦ s) 1 (0 : ℝ) := hasDerivAt_id 0
      have harg : HasDerivAt (fun s : ℝ ↦ x + s • single i (1 : ℝ)) (single i (1 : ℝ)) 0 := by
        simpa using (hasDerivAt_const (0 : ℝ) x).fun_add (hid.smul_const (single i (1 : ℝ)))
      have hfp : HasFDerivAt (fun y ↦ p (TauCeti.PDE.cylRadius y))
          (fderiv ℝ (fun y ↦ p (TauCeti.PDE.cylRadius y)) x) (x + (0 : ℝ) • single i (1 : ℝ)) := by
        simpa using hp.hasFDerivAt
      simpa [Function.comp_def] using hfp.comp_hasDerivAt 0 harg
    have hneg_line :
        HasDerivAt (fun s : ℝ ↦ p (TauCeti.PDE.cylRadius (x + (-s) • single i (1 : ℝ))))
          (-fderiv ℝ (fun y ↦ p (TauCeti.PDE.cylRadius y)) x (single i (1 : ℝ))) 0 := by
      have hneg : HasDerivAt (fun s : ℝ ↦ -s) (-1) (0 : ℝ) := (hasDerivAt_id 0).neg
      have hline0 : HasDerivAt (fun s : ℝ ↦ p (TauCeti.PDE.cylRadius (x + s • single i (1 : ℝ))))
          (fderiv ℝ (fun y ↦ p (TauCeti.PDE.cylRadius y)) x (single i (1 : ℝ))) (-0) := by
        simpa only [neg_zero] using hline
      simpa [Function.comp_def] using hline0.comp 0 hneg
    have heven : (fun s : ℝ ↦ p (TauCeti.PDE.cylRadius (x + (-s) • single i (1 : ℝ)))) =
        fun s : ℝ ↦ p (TauCeti.PDE.cylRadius (x + s • single i (1 : ℝ))) := by
      ext s
      congr 1
      rw [TauCeti.PDE.cylRadius_def, TauCeti.PDE.cylRadius_def]
      fin_cases i <;> simp [hx0.1, hx0.2]
    have heq := hline.unique (by rwa [heven] at hneg_line)
    linarith
  ext i
  exact hcomp i

/-- **Pure-swirl Navier–Stokes and Stokes reduction
(`\eqref{eq:pure-swirl}`–`\eqref{eq:scalar-standard}`, Remark `\ref{rem:old-remark}`)**: given
smooth radial amplitude $W$ and forcing $F$ satisfying the scalar parabolic equation
`\eqref{eq:scalar-standard}` off the axis, smoothness across the axis, and the boundary condition
$W(1, t) = 0$, $v = W e_\theta$ with radial pressure $P$ solves both the classical Navier–Stokes
system `\eqref{eq:NS}`–`\eqref{eq:boundary}` and the forced Stokes system with zero pressure. -/
theorem pureSwirl_reduces_NS_and_Stokes {I : Set ℝ} {W F : ℝ → ℝ → ℝ}
    (hv_cd : ∀ t ∈ I, ContDiffOn ℝ 2 (fun x ↦ pureSwirlVec (fun r ↦ W r t) x) cylinderSet)
    (hp_cd : ∀ t ∈ I, DifferentiableOn ℝ (fun x ↦ pureSwirlPressure (fun r ↦ W r t)
      (TauCeti.PDE.cylRadius x)) cylinderSet)
    (hv_t_diff : ∀ t ∈ I, ∀ x ∈ cylinderSet,
      DifferentiableAt ℝ (fun s ↦ pureSwirlVec (fun r ↦ W r s) x) t)
    (hv_axis_pde : ∀ t ∈ I, ∀ x ∈ cylinderSet, TauCeti.PDE.cylRadius x = 0 →
      deriv (fun s ↦ pureSwirlVec (fun r ↦ W r s) x) t -
        Δ (fun y ↦ pureSwirlVec (fun r ↦ W r t) y) x +
        ∇ (fun y ↦ pureSwirlPressure (fun r ↦ W r t) (TauCeti.PDE.cylRadius y)) x =
        pureSwirlVec (fun r ↦ F r t) x ∧
      TauCeti.PDE.directionalConvection (pureSwirlVec (fun r ↦ W r t))
        (pureSwirlVec (fun r ↦ W r t)) x = 0)
    (hW_r_cd : ∀ t ∈ I, ∀ r ∈ Ioo (0 : ℝ) 1, ContDiffAt ℝ 2 (fun ρ ↦ W ρ t) r)
    (hW_t_diff : ∀ t ∈ I, ∀ r ∈ Ioo (0 : ℝ) 1, DifferentiableAt ℝ (fun s ↦ W r s) t)
    (hp_r_deriv : ∀ t ∈ I, ∀ r ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (fun ρ ↦ pureSwirlPressure (fun ℓ ↦ W ℓ t) ρ) (W r t ^ 2 / r) r)
    (hW_pde : ∀ t ∈ I, ∀ r ∈ Ioo (0 : ℝ) 1,
      deriv (fun s ↦ W r s) t -
        (deriv (deriv (fun ρ ↦ W ρ t)) r + deriv (fun ρ ↦ W ρ t) r / r - W r t / r ^ 2) = F r t)
    (hW_bdry : ∀ t ∈ I, W 1 t = 0)
    (hv_bdry_diff : ∀ t ∈ I, ∃ U, IsOpen U ∧ horizontalBoundary ⊆ U ∧
      DifferentiableOn ℝ (fun x ↦ pureSwirlVec (fun r ↦ W r t) x) U) :
    IsClassicalNSOnCylinder I
      (fun z ↦ pureSwirlVec (fun r ↦ F r z.2) z.1)
      (fun z ↦ pureSwirlVec (fun r ↦ W r z.2) z.1)
      (fun z ↦ pureSwirlPressure (fun r ↦ W r z.2) (TauCeti.PDE.cylRadius z.1)) ∧
    IsClassicalStokesOnCylinder I
      (fun z ↦ pureSwirlVec (fun r ↦ F r z.2) z.1)
      (fun z ↦ pureSwirlVec (fun r ↦ W r z.2) z.1)
      (fun _ ↦ 0) := by
  have hdiv : ∀ t ∈ I, TauCeti.PDE.IsClassicalDivergenceFreeOn cylinderSet
      (fun x ↦ pureSwirlVec (fun r ↦ W r t) x) :=
    fun t ht ↦ ⟨(hv_cd t ht).differentiableOn (by simp), fun x hx ↦ by
      by_cases hr : TauCeti.PDE.cylRadius x = 0
      · have hx0 : x 0 = 0 ∧ x 1 = 0 := by
          by_contra h
          push Not at h
          have hpos : 0 < TauCeti.PDE.cylRadius x :=
            (TauCeti.PDE.cylRadius_pos_iff x).mpr (by tauto)
          linarith
        have hcont_fd : ContinuousOn
            (fderiv ℝ (fun y ↦ pureSwirlVec (fun r ↦ W r t) y)) cylinderSet :=
          (hv_cd t ht).continuousOn_fderiv_of_isOpen isOpen_cylinderSet (by simp)
        have htr_eq : ∀ L : Vec3 →L[ℝ] Vec3,
            LinearMap.trace ℝ Vec3 (L : Vec3 →ₗ[ℝ] Vec3) = ∑ i : Fin 3, L (single i (1 : ℝ)) i := by
          intro L
          let b := EuclideanSpace.basisFun (Fin 3) ℝ
          rw [LinearMap.trace_eq_matrix_trace ℝ b.toBasis, Matrix.trace]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hbi : b i = single i (1 : ℝ) := by
            ext j
            simp [b, EuclideanSpace.basisFun_apply]
          simp [LinearMap.toMatrix_apply, b, hbi]
        have htr_cont : Continuous
            (fun L : Vec3 →L[ℝ] Vec3 ↦ LinearMap.trace ℝ Vec3 (L : Vec3 →ₗ[ℝ] Vec3)) := by
          simp_rw [htr_eq, Fin.sum_univ_three]
          have hc (i : Fin 3) : Continuous (fun L : Vec3 →L[ℝ] Vec3 ↦ L (single i (1 : ℝ)) i) :=
            (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
              (ContinuousLinearMap.apply ℝ Vec3 (single i (1 : ℝ))).continuous
          exact ((hc 0).add (hc 1)).add (hc 2)
        have hcont_div : ContinuousAt
            (TauCeti.PDE.pointwiseDiv (fun y ↦ pureSwirlVec (fun ρ ↦ W ρ t) y)) x := by
          change ContinuousAt
            (fun y ↦ LinearMap.trace ℝ Vec3 (fderiv ℝ (fun z ↦ pureSwirlVec (fun ρ ↦ W ρ t) z) y :
              Vec3 →ₗ[ℝ] Vec3)) x
          exact htr_cont.continuousAt.comp (hcont_fd.continuousAt (isOpen_cylinderSet.mem_nhds hx))
        let seq : ℕ → Vec3 := fun n ↦ x + (1 / (n + 2 : ℝ)) • single 0 (1 : ℝ)
        have hseq_tend : Tendsto seq atTop (𝓝 x) := by
          have hinv0 : Tendsto (fun n : ℕ ↦ 1 / (((n + 1 : ℕ) : ℝ) + 1)) atTop (𝓝 0) :=
            tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)
          have hinv : Tendsto (fun n : ℕ ↦ (1 / (n + 2 : ℝ))) atTop (𝓝 0) :=
            hinv0.congr (fun n ↦ by push_cast; ring)
          have hsmul : Tendsto (fun n : ℕ ↦ (1 / (n + 2 : ℝ)) • single 0 (1 : ℝ))
              atTop (𝓝 (0 : Vec3)) := by
            simpa using hinv.smul_const (single 0 (1 : ℝ))
          simpa [seq] using hsmul.const_add x
        have hseq_zero : (fun n ↦ TauCeti.PDE.pointwiseDiv (fun y ↦ pureSwirlVec (fun ρ ↦ W ρ t) y)
            (seq n)) = fun _ ↦ 0 := funext fun n ↦ by
          have hpos_d : (0 : ℝ) < 1 / (n + 2 : ℝ) := by positivity
          have hlt_d : 1 / (n + 2 : ℝ) < 1 := by
            rw [div_lt_one (by positivity)]
            linarith
          have hrad_seq : TauCeti.PDE.cylRadius (seq n) = 1 / (n + 2 : ℝ) := by
            rw [TauCeti.PDE.cylRadius_def]
            have h0 : seq n 0 = 1 / (n + 2 : ℝ) := by simp [seq, hx0.1]
            have h1 : seq n 1 = 0 := by simp [seq, hx0.2]
            rw [h0, h1, zero_pow two_ne_zero, add_zero, Real.sqrt_sq hpos_d.le]
          have hmem_seq : seq n ∈ cylinderSet :=
            ⟨by rw [hrad_seq]; exact hlt_d, by simp [seq, hx.2.1], by simp [seq, hx.2.2]⟩
          have hne_seq : TauCeti.PDE.cylRadius (seq n) ≠ 0 := by
            rw [hrad_seq]
            exact hpos_d.ne'
          exact pointwiseDiv_pureSwirlVec_eq_zero hne_seq
            ((hW_r_cd t ht _ ⟨(TauCeti.PDE.cylRadius_ne_zero_iff _).mp hne_seq,
              hmem_seq.1⟩).differentiableAt (by norm_num))
        have hlim := hcont_div.tendsto.comp hseq_tend
        rw [Function.comp_def, hseq_zero] at hlim
        exact tendsto_nhds_unique hlim tendsto_const_nhds
      · exact pointwiseDiv_pureSwirlVec_eq_zero hr
          ((hW_r_cd t ht _ ⟨(TauCeti.PDE.cylRadius_ne_zero_iff x).mp hr, hx.1⟩).differentiableAt
            (by norm_num))⟩
  have hmom_stokes : ∀ t ∈ I, ∀ x ∈ cylinderSet,
      deriv (fun s ↦ pureSwirlVec (fun r ↦ W r s) x) t -
        Δ (fun y ↦ pureSwirlVec (fun r ↦ W r t) y) x =
        pureSwirlVec (fun r ↦ F r t) x := by
    intro t ht x hx
    by_cases hr : TauCeti.PDE.cylRadius x = 0
    · obtain ⟨hax, _⟩ := hv_axis_pde t ht x hx hr
      have hgrad0 : ∇ (fun y ↦ pureSwirlPressure (fun r ↦ W r t) (TauCeti.PDE.cylRadius y)) x = 0 :=
        gradient_radial_eq_zero_of_cylRadius_eq_zero hr
          ((hp_cd t ht).differentiableAt (isOpen_cylinderSet.mem_nhds hx))
      rw [hgrad0, add_zero] at hax
      exact hax
    · have hr_mem : TauCeti.PDE.cylRadius x ∈ Ioo (0 : ℝ) 1 :=
        ⟨(TauCeti.PDE.cylRadius_ne_zero_iff x).mp hr, hx.1⟩
      have hlap := laplacian_pureSwirlVec hr (hW_r_cd t ht _ hr_mem)
      have hdt : deriv (fun s ↦ pureSwirlVec (fun r ↦ W r s) x) t =
          deriv (fun s ↦ W (TauCeti.PDE.cylRadius x) s) t • TauCeti.PDE.cylBasisPhi x := by
        have hfn : (fun s ↦ pureSwirlVec (fun r ↦ W r s) x) =
            fun s ↦ W (TauCeti.PDE.cylRadius x) s • TauCeti.PDE.cylBasisPhi x := by
          ext s
          rw [pureSwirlVec_def, ite_eq_right hr]
        rw [hfn]
        have hd := (hW_t_diff t ht _ hr_mem).hasDerivAt.smul_const (TauCeti.PDE.cylBasisPhi x)
        exact hd.deriv
      rw [hdt, hlap, pureSwirlVec_def, ite_eq_right hr, ← sub_smul]
      congr 1
      exact hW_pde t ht _ hr_mem
  have hconv_grad : ∀ t ∈ I, ∀ x ∈ cylinderSet,
      TauCeti.PDE.directionalConvection (pureSwirlVec (fun r ↦ W r t))
          (pureSwirlVec (fun r ↦ W r t)) x +
        ∇ (fun y ↦ pureSwirlPressure (fun r ↦ W r t) (TauCeti.PDE.cylRadius y)) x = 0 := by
    intro t ht x hx
    by_cases hr : TauCeti.PDE.cylRadius x = 0
    · obtain ⟨_, hc0⟩ := hv_axis_pde t ht x hx hr
      have hg0 : ∇ (fun y ↦ pureSwirlPressure (fun r ↦ W r t) (TauCeti.PDE.cylRadius y)) x = 0 :=
        gradient_radial_eq_zero_of_cylRadius_eq_zero hr
          ((hp_cd t ht).differentiableAt (isOpen_cylinderSet.mem_nhds hx))
      rw [hc0, hg0, add_zero]
    · have hr_mem : TauCeti.PDE.cylRadius x ∈ Ioo (0 : ℝ) 1 :=
        ⟨(TauCeti.PDE.cylRadius_ne_zero_iff x).mp hr, hx.1⟩
      have hW_diff : DifferentiableAt ℝ (fun ρ ↦ W ρ t) (TauCeti.PDE.cylRadius x) :=
        (hW_r_cd t ht _ hr_mem).differentiableAt (by norm_num)
      have hconv := directionalConvection_pureSwirlVec hr hW_diff
      have hp_grad :
          ∇ (fun y ↦ pureSwirlPressure (fun r ↦ W r t) (TauCeti.PDE.cylRadius y)) x =
            (W (TauCeti.PDE.cylRadius x) t ^ 2 / TauCeti.PDE.cylRadius x) •
              TauCeti.PDE.cylBasisRho x := by
        let f : ℝ × ℝ → ℝ := fun q ↦ pureSwirlPressure (fun ℓ ↦ W ℓ t) q.1
        have hf_diff : DifferentiableAt ℝ f (TauCeti.PDE.cylCoords x) :=
          ((hp_r_deriv t ht _ hr_mem).differentiableAt.comp (TauCeti.PDE.cylCoords x)
            differentiableAt_fst :
            DifferentiableAt ℝ (pureSwirlPressure (fun ℓ ↦ W ℓ t) ∘ Prod.fst)
              (TauCeti.PDE.cylCoords x))
        have hbr := TauCeti.PDE.gradient_axisymmetricScalarField hr hf_diff
        have hax : TauCeti.PDE.axisymmetricScalarField f =
            fun y ↦ pureSwirlPressure (fun r ↦ W r t) (TauCeti.PDE.cylRadius y) := rfl
        have hpR : TauCeti.PDE.partialRho f (TauCeti.PDE.cylCoords x) =
            W (TauCeti.PDE.cylRadius x) t ^ 2 / TauCeti.PDE.cylRadius x := by
          rw [TauCeti.PDE.partialRho_def, TauCeti.PDE.cylCoords_apply]
          exact (hp_r_deriv t ht _ hr_mem).deriv
        have hpZ : TauCeti.PDE.partialZ f (TauCeti.PDE.cylCoords x) = 0 := by
          rw [TauCeti.PDE.partialZ_def]
          dsimp only [f]
          exact deriv_const _ _
        rw [← hax, hbr, hpR, hpZ, zero_smul, add_zero]
      rw [hconv, hp_grad, neg_smul, neg_add_cancel]
  have hbdry : ∀ t ∈ I, SatisfiesCylinderBoundary (fun x ↦ pureSwirlVec (fun r ↦ W r t) x) := by
    intro t ht
    refine ⟨fun x hx ↦ ?_, ?_⟩
    · have hr1 : TauCeti.PDE.cylRadius x = 1 := hx.1
      dsimp only
      rw [pureSwirlVec_def, ite_eq_right (by rw [hr1]; exact one_ne_zero), hr1, hW_bdry t ht,
        zero_smul]
    · obtain ⟨U, hU_open, hHU, hv_U⟩ := hv_bdry_diff t ht
      refine (satisfiesHorizontalFreeSlip_iff_derivZ hU_open hHU hv_U).mpr fun x hx ↦ ?_
      have h2 : pureSwirlVec (fun r ↦ W r t) x 2 = 0 := by
        dsimp only [pureSwirlVec]
        split_ifs <;> simp
      have hz_const : ∀ j : Fin 3,
          fderiv ℝ (fun y ↦ pureSwirlVec (fun r ↦ W r t) y j) x TauCeti.PDE.cylBasisZ = 0 := by
        intro j
        have hdiff_x : DifferentiableAt ℝ (fun y ↦ pureSwirlVec (fun r ↦ W r t) y j) x :=
          (EuclideanSpace.proj (𝕜 := ℝ) j).differentiableAt.comp x
            (hv_U.differentiableAt (hU_open.mem_nhds (hHU hx)))
        have hline : HasDerivAt
            (fun s : ℝ ↦ pureSwirlVec (fun r ↦ W r t) (x + s • TauCeti.PDE.cylBasisZ) j)
            (fderiv ℝ (fun y ↦ pureSwirlVec (fun r ↦ W r t) y j) x TauCeti.PDE.cylBasisZ) 0 := by
          have hid : HasDerivAt (fun s : ℝ ↦ s) 1 (0 : ℝ) := hasDerivAt_id 0
          have harg : HasDerivAt (fun s : ℝ ↦ x + s • TauCeti.PDE.cylBasisZ)
              TauCeti.PDE.cylBasisZ 0 := by
            simpa using (hasDerivAt_const (0 : ℝ) x).fun_add (hid.smul_const TauCeti.PDE.cylBasisZ)
          have hfx : HasFDerivAt (fun y ↦ pureSwirlVec (fun r ↦ W r t) y j)
              (fderiv ℝ (fun y ↦ pureSwirlVec (fun r ↦ W r t) y j) x)
              (x + (0 : ℝ) • TauCeti.PDE.cylBasisZ) := by
            simpa using hdiff_x.hasFDerivAt
          simpa [Function.comp_def] using hfx.comp_hasDerivAt 0 harg
        have hconst : (fun s : ℝ ↦ pureSwirlVec (fun r ↦ W r t) (x + s • TauCeti.PDE.cylBasisZ) j) =
            fun _ ↦ pureSwirlVec (fun r ↦ W r t) x j := by
          ext s
          have hr_eq : TauCeti.PDE.cylRadius (x + s • TauCeti.PDE.cylBasisZ) =
              TauCeti.PDE.cylRadius x := by
            rw [TauCeti.PDE.cylRadius_def, TauCeti.PDE.cylRadius_def]
            simp [TauCeti.PDE.cylBasisZ_zero, TauCeti.PDE.cylBasisZ_one]
          have hphi_eq : TauCeti.PDE.cylBasisPhi (x + s • TauCeti.PDE.cylBasisZ) =
              TauCeti.PDE.cylBasisPhi x := by
            ext i
            fin_cases i <;>
              simp [TauCeti.PDE.cylBasisPhi_zero, TauCeti.PDE.cylBasisPhi_one,
                TauCeti.PDE.cylBasisPhi_two, TauCeti.PDE.cylBasisZ_zero, TauCeti.PDE.cylBasisZ_one,
                hr_eq]
          exact congrArg (fun v : Vec3 ↦ v j) (by simp only [pureSwirlVec_def, hr_eq, hphi_eq])
        rw [hconst] at hline
        exact hline.unique (hasDerivAt_const 0 _)
      exact ⟨h2, hz_const 0, hz_const 1⟩
  refine ⟨⟨fun t ht ↦ ⟨hv_cd t ht, hdiv t ht, hp_cd t ht, fun x hx ↦ ⟨hv_t_diff t ht x hx, ?_⟩⟩,
      hbdry⟩,
    ⟨fun t ht ↦ ⟨hv_cd t ht, hdiv t ht, differentiableOn_const (0 : ℝ), fun x hx ↦
      ⟨hv_t_diff t ht x hx, ?_⟩⟩, hbdry⟩⟩
  · have hms := hmom_stokes t ht x hx
    have hcg := hconv_grad t ht x hx
    have hcalc : deriv (fun s ↦ pureSwirlVec (fun r ↦ W r s) x) t +
        TauCeti.PDE.directionalConvection (pureSwirlVec (fun r ↦ W r t))
          (pureSwirlVec (fun r ↦ W r t)) x -
        (1 : ℝ) • Δ (fun y ↦ pureSwirlVec (fun r ↦ W r t) y) x +
        ∇ (fun y ↦ pureSwirlPressure (fun r ↦ W r t) (TauCeti.PDE.cylRadius y)) x =
        pureSwirlVec (fun r ↦ F r t) x := by
      rw [one_smul]
      calc deriv (fun s ↦ pureSwirlVec (fun r ↦ W r s) x) t +
            TauCeti.PDE.directionalConvection (pureSwirlVec (fun r ↦ W r t))
              (pureSwirlVec (fun r ↦ W r t)) x -
            Δ (fun y ↦ pureSwirlVec (fun r ↦ W r t) y) x +
            ∇ (fun y ↦ pureSwirlPressure (fun r ↦ W r t) (TauCeti.PDE.cylRadius y)) x
          = (deriv (fun s ↦ pureSwirlVec (fun r ↦ W r s) x) t -
              Δ (fun y ↦ pureSwirlVec (fun r ↦ W r t) y) x) +
            (TauCeti.PDE.directionalConvection (pureSwirlVec (fun r ↦ W r t))
              (pureSwirlVec (fun r ↦ W r t)) x +
              ∇ (fun y ↦ pureSwirlPressure (fun r ↦ W r t) (TauCeti.PDE.cylRadius y)) x) := by abel
        _ = pureSwirlVec (fun r ↦ F r t) x + 0 := by rw [hms, hcg]
        _ = pureSwirlVec (fun r ↦ F r t) x := add_zero _
    simpa using hcalc
  · have hgrad0 : ∇ (fun _ : Vec3 ↦ (0 : ℝ)) x = 0 := by simp [gradient]
    rw [hgrad0, add_zero]
    exact hmom_stokes t ht x hx

end Papers.arxiv_2608_11553
