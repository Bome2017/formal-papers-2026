module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Allan McRobie, "A Complete Graphic Statics
   for Rigid-Jointed 3D Frames. Part 3: Loops for Kinematics", arXiv:2603.16488 (v1),
   https://arxiv.org/abs/2603.16488v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_16488.Exterior4D
public import Papers.arxiv_2603_16488.LoopsAndTransport
public import Papers.arxiv_2603_16488.BeamVirtualWork

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Linear Elastic Beams, Canonical Cantilevers, Gamma Frame, and 3D Frames

Formalizes linear elastic Euler-Bernoulli beams, canonical cantilever flexure examples, the
rigidly-jointed $\Gamma$ frame, and the general 3D rigid-jointed frame Principle of Virtual Work
from Allan McRobie's *A Complete Graphic Statics for Rigid-Jointed 3D Frames. Part 3: Loops for
Kinematics* (`arXiv:2603.16488v1`).

## Main declarations

- `cantilever_endMoment_virtualWork4D_general`, `cantilever_tipLoad_virtualWork4D_general`:
  material-independent 4D virtual work decompositions for clamped-base cantilevers under pure end
  moment (`S = 0`) and transverse tip load (`M_K = 0`), requiring no constitutive law.
- `ElasticBeam`, `IsCantilever`: Euler-Bernoulli beam with positive span `L` and flexural
  rigidity `EI` satisfying the constitutive law `κ(x) = M(x) / EI`, and clamped-base cantilevers.
- `cantilever_endMoment_virtualWork4D`, `cantilever_endMoment_slope`,
  `cantilever_endMoment_tipDeflection`, `cantileverEndMomentBeam`: 4D virtual work, end slope
  `θ_K = M_K L / EI`, and tip deflection `v_K = M_K L^2 / (2 EI)` for a cantilever under applied
  end moment `M_K`.
- `cantilever_tipLoad_virtualWork4D`, `cantilever_tipLoad_deflection`, `cantileverTipLoadBeam`,
  `cantilever_tipLoad_erratum_counterexample`: 4D virtual work, tip deflection
  `v_K = S L^3 / (3 EI)`, end slope `θ_K = S L^2 / (2 EI)`, cubic polynomial witness, and
  explicit counterexample to the factor-of-3-omitted formula `v_K = S L^3 / EI`.
- `GammaFrame`, `gammaVirtualColEq`, `gammaVirtualBeamEq`, `gammaFrameVirtualWork4D`,
  `gammaFrame_virtualWork4D_eq_tipDeflection`, `gammaFrame_tipLoad_colVirtualWork4D`,
  `gammaFrame_tipLoad_beamVirtualWork4D`, `gammaFrame_tipLoad_virtualWork4D`,
  `gammaFrame_tipLoad_deflection`, `gammaFrameUnderTipLoad`,
  `gammaFrameUnderTipLoad_hypotheses`, `gammaFrameUnderTipLoad_tipDeflection`,
  `gammaFrameUnderTipLoad_virtualWork4D`: rigidly-jointed $\Gamma$ frame, member-by-member
  cancellation of corner joint rotation virtual work, general Force Method column/beam 4D virtual
  work volumes and tip deflection `F L^2 / EI * (H + L / 3)` under vertical tip load `F`, and
  explicit witness verification.
- `Frame3D`, `FrameEquilibrium`, `frame3D_virtualWork4D_eq`,
  `frame3D_rigidMotion_virtualWork4D_eq_zero`, `spatialLFrame`, `spatialLFrameEquilibrium`:
  general 3D rigid-jointed frame equilibrium, 4D Principle of Virtual Work, vanishing virtual work
  for global rigid-body infinitesimal motions, and a non-degenerate spatial L-frame witness.

## Source correspondence

- Section 2.3, Figure 13 (`cantilever_endMoment_virtualWork4D_general`,
  `cantilever_tipLoad_virtualWork4D_general`, `ElasticBeam`, `IsCantilever`,
  `cantilever_endMoment_*`, `cantilever_tipLoad_*`, `cantilever_tipLoad_erratum_counterexample`):
  material-independent virtual work decompositions and canonical elastic cantilever examples.
- Section 2.4, Figure 15 (`GammaFrame`, `gammaFrameVirtualWork4D`,
  `gammaFrame_virtualWork4D_eq_tipDeflection`, `gammaFrame_tipLoad_*`, `gammaFrameUnderTipLoad*`):
  virtual work, general Force Method column/beam volumes, and tip deflection of a loaded $\Gamma$
  frame.
- Sections 1.2, 2, 3 (`Frame3D`, `FrameEquilibrium`, `frame3D_virtualWork4D_eq`,
  `frame3D_rigidMotion_virtualWork4D_eq_zero`, `spatialLFrame`, `spatialLFrameEquilibrium`):
  general 3D frame equilibrium and 4D virtual work.

## Formalization Notes

- Section 2.3 (`main3.tex:346`, `arXiv:2603.16488v1`; witnessed by
  `cantilever_tipLoad_erratum_counterexample`): for a uniform elastic cantilever of span `L` and
  flexural rigidity `EI` carrying a transverse tip load `S`, equating internal flexural virtual
  work `(S^2 L^3) / (3 EI)` to external work `S v_K` yields `v_K = S L^3 / (3 EI)` rather than
  `S L^3 / EI` (where the factor `1 / 3` from the preceding sentence is omitted).
-/

@[expose] public section

open MeasureTheory
open scoped InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2603_16488

/-! ### 1. Linear Elastic Euler-Bernoulli Beams & Canonical Cantilever Examples -/

/-- Material-independent 4D virtual work decomposition for a clamped-base cantilever (`v_J = 0`,
`θ_J = 0`) under pure end moment (`S = 0`): base-moment work and tip-shear work vanish, leaving
`(E.M_K * C.θK) • unitVol4 = beamVirtualWork4D E C` without any constitutive assumption. -/
theorem cantilever_endMoment_virtualWork4D_general {L : ℝ}
    (E : BeamEquilibrium L) (C : BeamCompatibility L)
    (hvJ : C.vJ = 0) (hθJ : C.θJ = 0) (hS : E.S = 0) :
    E.M_J * C.θJ = 0 ∧ E.S * C.vK = 0 ∧
      (E.M_K * C.θK) • unitVol4 = beamVirtualWork4D E C := by
  refine ⟨by rw [hθJ, mul_zero], by rw [hS, zero_mul], ?_⟩
  have hpvw := beam_principle_of_virtual_work_4D E C
  rw [BeamEquilibrium.S_K_def, BeamEquilibrium.S_J_def, hS, hvJ, hθJ] at hpvw
  simpa using hpvw

/-- Material-independent 4D virtual work decomposition for a clamped-base cantilever (`v_J = 0`,
`θ_J = 0`) under a transverse tip load (`M_K = 0`): end-moment virtual work vanishes at both ends,
leaving `(E.S * C.vK) • unitVol4 = beamVirtualWork4D E C` without any constitutive assumption. -/
theorem cantilever_tipLoad_virtualWork4D_general {L : ℝ}
    (E : BeamEquilibrium L) (C : BeamCompatibility L)
    (hvJ : C.vJ = 0) (hθJ : C.θJ = 0) (hMK : E.M_K = 0) :
    E.M_K * C.θK = 0 ∧ E.M_J * C.θJ = 0 ∧
      (E.S * C.vK) • unitVol4 = beamVirtualWork4D E C := by
  refine ⟨by rw [hMK, zero_mul], by rw [hθJ, mul_zero], ?_⟩
  have hpvw := beam_principle_of_virtual_work_4D E C
  rw [BeamEquilibrium.S_K_def, BeamEquilibrium.S_J_def, hMK, hvJ, hθJ] at hpvw
  simpa using hpvw

/-- Linear elastic Euler-Bernoulli beam on `[0, L]` with positive span `L` and flexural rigidity
`EI`, coupling equilibrium bending moment `M(x)` and compatibility curvature `κ(x) = M(x) / EI`. -/
@[ext]
structure ElasticBeam (L EI : ℝ) where
  /-- Positivity of beam span `L`. -/
  hL : 0 < L
  /-- Positivity of flexural rigidity `EI`. -/
  hEI : 0 < EI
  /-- Internal and boundary force-moment equilibrium system. -/
  eq : BeamEquilibrium L
  /-- Kinematic deflection-slope-curvature compatibility system. -/
  comp : BeamCompatibility L
  /-- Linear elastic moment-curvature constitutive relation `κ(x) = M(x) / EI` on `[0, L]`. -/
  constitutive : ∀ x ∈ Set.Icc 0 L, comp.κ x = eq.M x / EI

/-- Cantilever boundary condition requiring zero deflection and zero slope at the clamped start
node `J` (`x = 0`). -/
def IsCantilever {L EI : ℝ} (B : ElasticBeam L EI) : Prop :=
  B.comp.vJ = 0 ∧ B.comp.θJ = 0

theorem isCantilever_def {L EI : ℝ} (B : ElasticBeam L EI) :
    IsCantilever B ↔ B.comp.vJ = 0 ∧ B.comp.θJ = 0 :=
  Iff.rfl

@[simp]
theorem isCantilever_iff {L EI : ℝ} (B : ElasticBeam L EI) :
    IsCantilever B ↔ B.comp.v 0 = 0 ∧ B.comp.θ 0 = 0 := by
  simp [isCantilever_def]

/-- Zero start-node deflection `v_J = 0` for a cantilever beam. -/
theorem IsCantilever.vJ_eq {L EI : ℝ} {B : ElasticBeam L EI} (h : IsCantilever B) :
    B.comp.vJ = 0 :=
  h.1

/-- Zero start-node slope `θ_J = 0` for a cantilever beam. -/
theorem IsCantilever.θJ_eq {L EI : ℝ} {B : ElasticBeam L EI} (h : IsCantilever B) :
    B.comp.θJ = 0 :=
  h.2

/-- Zero deflection `v(0) = 0` at the clamped base `x = 0` of a cantilever beam. -/
theorem IsCantilever.v_zero {L EI : ℝ} {B : ElasticBeam L EI} (h : IsCantilever B) :
    B.comp.v 0 = 0 := by
  simpa using h.1

/-- Zero slope `θ(0) = 0` at the clamped base `x = 0` of a cantilever beam. -/
theorem IsCantilever.θ_zero {L EI : ℝ} {B : ElasticBeam L EI} (h : IsCantilever B) :
    B.comp.θ 0 = 0 := by
  simpa using h.2

private theorem endMoment_moment_eq {L EI : ℝ} (B : ElasticBeam L EI) (hS : B.eq.S = 0)
    {x : ℝ} (hx : x ∈ Set.Icc 0 L) :
    B.eq.M x = B.eq.M_K := by
  have hML : B.eq.M L = -B.eq.M_J - B.eq.S * L := B.eq.M_eq L (Set.right_mem_Icc.2 B.hL.le)
  rw [B.eq.M_K_eq, hS, zero_mul, sub_zero] at hML
  have hMx : B.eq.M x = -B.eq.M_J - B.eq.S * x := B.eq.M_eq x hx
  rw [hMx, hS, zero_mul, sub_zero, hML]

private theorem endMoment_slope_at {L EI : ℝ} (B : ElasticBeam L EI)
    (hCant : IsCantilever B) (hS : B.eq.S = 0) {x : ℝ} (hx : x ∈ Set.Icc 0 L) :
    B.comp.θ x = B.eq.M_K * x / EI := by
  have hderiv : ∀ t ∈ Set.uIcc 0 x, HasDerivAt B.comp.θ (B.eq.M_K / EI) t := by
    intro t ht
    rw [Set.uIcc_of_le hx.1] at ht
    have htL : t ∈ Set.Icc 0 L := Set.Icc_subset_Icc_right hx.2 ht
    have hκ : B.comp.κ t = B.eq.M_K / EI := by
      rw [B.constitutive t htL, endMoment_moment_eq B hS htL]
    exact hκ ▸ B.comp.hasDeriv_θ t htL
  have hftc : (∫ _t in (0 : ℝ)..x, B.eq.M_K / EI) = B.comp.θ x - B.comp.θ 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv intervalIntegrable_const
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, hCant.θ_zero, sub_zero] at hftc
  rw [← hftc]
  ring

/-- 4D virtual work for a cantilever beam under an applied end moment `M_K` (zero shear `S = 0`):
both the internal flexural virtual work and the external end-moment virtual work equal
`((M_K ^ 2 * L) / EI) • unitVol4`. -/
theorem cantilever_endMoment_virtualWork4D {L EI : ℝ} (B : ElasticBeam L EI)
    (hCant : IsCantilever B) (hS : B.eq.S = 0) :
    beamVirtualWork4D B.eq B.comp = ((B.eq.M_K ^ 2 * L) / EI) • unitVol4 ∧
      (B.eq.M_K * B.comp.θK) • unitVol4 = ((B.eq.M_K ^ 2 * L) / EI) • unitVol4 := by
  have hcongr : Set.EqOn (fun x ↦ B.eq.M x * B.comp.κ x)
      (fun _ ↦ B.eq.M_K ^ 2 / EI) (Set.uIcc 0 L) := by
    intro x hx
    rw [Set.uIcc_of_le B.hL.le] at hx
    dsimp only
    rw [B.constitutive x hx, endMoment_moment_eq B hS hx]
    ring
  have hint : (∫ x in (0 : ℝ)..L, B.eq.M x * B.comp.κ x) = (B.eq.M_K ^ 2 * L) / EI := by
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const, sub_zero,
      smul_eq_mul]
    ring
  have hvw : beamVirtualWork4D B.eq B.comp = ((B.eq.M_K ^ 2 * L) / EI) • unitVol4 := by
    rw [beamVirtualWork4D_eq, hint]
  refine ⟨hvw, ?_⟩
  have hpvw := beam_principle_of_virtual_work_4D B.eq B.comp
  rw [hvw] at hpvw
  have hSK : B.eq.S_K = 0 := by
    rw [BeamEquilibrium.S_K_def, hS]
  have hext : B.eq.M_K * B.comp.θK + B.eq.M_J * B.comp.θJ +
      B.eq.S_K * B.comp.vK + B.eq.S_J * B.comp.vJ = B.eq.M_K * B.comp.θK := by
    rw [hCant.θJ_eq, hCant.vJ_eq, hSK]
    ring
  rwa [hext] at hpvw

/-- End slope `θ_K = M_K * L / EI` of a cantilever beam under an applied end moment `M_K`. -/
theorem cantilever_endMoment_slope {L EI : ℝ} (B : ElasticBeam L EI)
    (hCant : IsCantilever B) (hS : B.eq.S = 0) :
    B.comp.θK = B.eq.M_K * L / EI := by
  rw [BeamCompatibility.θK_def]
  exact endMoment_slope_at B hCant hS (Set.right_mem_Icc.2 B.hL.le)

/-- Tip deflection `v_K = M_K * L ^ 2 / (2 * EI)` of a cantilever under applied end moment `M_K`. -/
theorem cantilever_endMoment_tipDeflection {L EI : ℝ} (B : ElasticBeam L EI)
    (hCant : IsCantilever B) (hS : B.eq.S = 0) :
    B.comp.vK = B.eq.M_K * L ^ 2 / (2 * EI) := by
  have hderiv : ∀ x ∈ Set.uIcc 0 L, HasDerivAt B.comp.v (B.eq.M_K * x / EI) x := by
    intro x hx
    rw [Set.uIcc_of_le B.hL.le] at hx
    have hθ : B.comp.θ x = B.eq.M_K * x / EI := endMoment_slope_at B hCant hS hx
    exact hθ ▸ B.comp.hasDeriv_v x hx
  have hcont : ContinuousOn (fun x : ℝ ↦ B.eq.M_K * x / EI) (Set.uIcc 0 L) :=
    ((continuous_const.mul continuous_id).div_const EI).continuousOn
  have hftc : (∫ x in (0 : ℝ)..L, B.eq.M_K * x / EI) = B.comp.v L - B.comp.v 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
  have hanti : ∀ x ∈ Set.uIcc 0 L,
      HasDerivAt (fun t : ℝ ↦ B.eq.M_K * t ^ 2 / (2 * EI)) (B.eq.M_K * x / EI) x := by
    intro x _
    have h1 : HasDerivAt (fun t : ℝ ↦ B.eq.M_K * t ^ 2 / (2 * EI))
        (B.eq.M_K * (2 * x ^ (2 - 1)) / (2 * EI)) x :=
      ((hasDerivAt_pow 2 x).const_mul B.eq.M_K).div_const (2 * EI)
    exact h1.congr_deriv (by norm_num; ring)
  have hint : (∫ x in (0 : ℝ)..L, B.eq.M_K * x / EI) = B.eq.M_K * L ^ 2 / (2 * EI) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hanti hcont.intervalIntegrable]
    ring
  rw [BeamCompatibility.vK_def]
  have hv0 : B.comp.v 0 = 0 := hCant.v_zero
  linarith

/-- Explicit quadratic-deflection witness inhabiting `ElasticBeam L EI` for a cantilever beam
carrying an applied end moment `M_K`. -/
noncomputable def cantileverEndMomentBeam (L EI M_K : ℝ) (hL : 0 < L) (hEI : 0 < EI) :
    ElasticBeam L EI where
  hL := hL
  hEI := hEI
  eq := BeamEquilibrium.ofShearMoment hL.le 0 (-M_K)
  comp := BeamCompatibility.ofQuadratic hL.le 0 0 (M_K / EI)
  constitutive := fun x _ ↦ by
    simp

@[simp]
theorem cantileverEndMomentBeam_eq_S (L EI M_K : ℝ) (hL : 0 < L) (hEI : 0 < EI) :
    (cantileverEndMomentBeam L EI M_K hL hEI).eq.S = 0 :=
  rfl

@[simp]
theorem cantileverEndMomentBeam_eq_M_J (L EI M_K : ℝ) (hL : 0 < L) (hEI : 0 < EI) :
    (cantileverEndMomentBeam L EI M_K hL hEI).eq.M_J = -M_K :=
  rfl

@[simp]
theorem cantileverEndMomentBeam_eq_M_K (L EI M_K : ℝ) (hL : 0 < L) (hEI : 0 < EI) :
    (cantileverEndMomentBeam L EI M_K hL hEI).eq.M_K = M_K := by
  simp [cantileverEndMomentBeam]

@[simp]
theorem cantileverEndMomentBeam_eq_M (L EI M_K x : ℝ) (hL : 0 < L) (hEI : 0 < EI) :
    (cantileverEndMomentBeam L EI M_K hL hEI).eq.M x = M_K := by
  simp [cantileverEndMomentBeam]

@[simp]
theorem cantileverEndMomentBeam_comp_v (L EI M_K x : ℝ) (hL : 0 < L) (hEI : 0 < EI) :
    (cantileverEndMomentBeam L EI M_K hL hEI).comp.v x = (M_K / EI) * x ^ 2 / 2 := by
  simp [cantileverEndMomentBeam]

@[simp]
theorem cantileverEndMomentBeam_comp_θ (L EI M_K x : ℝ) (hL : 0 < L) (hEI : 0 < EI) :
    (cantileverEndMomentBeam L EI M_K hL hEI).comp.θ x = (M_K / EI) * x := by
  simp [cantileverEndMomentBeam]

@[simp]
theorem cantileverEndMomentBeam_comp_κ (L EI M_K x : ℝ) (hL : 0 < L) (hEI : 0 < EI) :
    (cantileverEndMomentBeam L EI M_K hL hEI).comp.κ x = M_K / EI :=
  rfl

/-- Verification that the end-moment beam witness `cantileverEndMomentBeam` satisfies the
cantilever boundary condition. -/
theorem cantileverEndMomentBeam_isCantilever (L EI M_K : ℝ) (hL : 0 < L) (hEI : 0 < EI) :
    IsCantilever (cantileverEndMomentBeam L EI M_K hL hEI) := by
  simp [isCantilever_iff]

private theorem tipLoad_moment_eq {L EI : ℝ} (B : ElasticBeam L EI) (hMK : B.eq.M_K = 0)
    {x : ℝ} (hx : x ∈ Set.Icc 0 L) :
    B.eq.M x = B.eq.S * (L - x) := by
  have hML : B.eq.M L = -B.eq.M_J - B.eq.S * L := B.eq.M_eq L (Set.right_mem_Icc.2 B.hL.le)
  rw [B.eq.M_K_eq, hMK] at hML
  have hMx : B.eq.M x = -B.eq.M_J - B.eq.S * x := B.eq.M_eq x hx
  linarith

private theorem tipLoad_slope_at {L EI : ℝ} (B : ElasticBeam L EI)
    (hCant : IsCantilever B) (hMK : B.eq.M_K = 0) {x : ℝ} (hx : x ∈ Set.Icc 0 L) :
    B.comp.θ x = B.eq.S * (2 * L * x - x ^ 2) / (2 * EI) := by
  have hderiv : ∀ t ∈ Set.uIcc 0 x, HasDerivAt B.comp.θ (B.eq.S * (L - t) / EI) t := by
    intro t ht
    rw [Set.uIcc_of_le hx.1] at ht
    have htL : t ∈ Set.Icc 0 L := Set.Icc_subset_Icc_right hx.2 ht
    have hκ : B.comp.κ t = B.eq.S * (L - t) / EI := by
      rw [B.constitutive t htL, tipLoad_moment_eq B hMK htL]
    exact hκ ▸ B.comp.hasDeriv_θ t htL
  have hcont : ContinuousOn (fun t : ℝ ↦ B.eq.S * (L - t) / EI) (Set.uIcc 0 x) :=
    ((continuous_const.mul (continuous_const.sub continuous_id)).div_const EI).continuousOn
  have hftc : (∫ t in (0 : ℝ)..x, B.eq.S * (L - t) / EI) = B.comp.θ x - B.comp.θ 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
  have hanti : ∀ t ∈ Set.uIcc 0 x,
      HasDerivAt (fun s : ℝ ↦ B.eq.S * (2 * L * s - s ^ 2) / (2 * EI))
        (B.eq.S * (L - t) / EI) t := by
    intro t _
    have h1 : HasDerivAt (fun s : ℝ ↦ 2 * L * s - s ^ 2) (2 * L * 1 - 2 * t ^ (2 - 1)) t :=
      ((hasDerivAt_id t).const_mul (2 * L)).sub (hasDerivAt_pow 2 t)
    have h2 : HasDerivAt (fun s : ℝ ↦ B.eq.S * (2 * L * s - s ^ 2) / (2 * EI))
        (B.eq.S * (2 * L * 1 - 2 * t ^ (2 - 1)) / (2 * EI)) t :=
      (h1.const_mul B.eq.S).div_const (2 * EI)
    exact h2.congr_deriv (by norm_num; ring)
  have hint : (∫ t in (0 : ℝ)..x, B.eq.S * (L - t) / EI) =
      B.eq.S * (2 * L * x - x ^ 2) / (2 * EI) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hanti hcont.intervalIntegrable]
    ring
  have hθ0 : B.comp.θ 0 = 0 := hCant.θ_zero
  linarith

/-- 4D virtual work for a cantilever beam under a transverse tip load `S` (`M_K = 0`):
both the internal flexural virtual work and the external tip-load virtual work equal
`((S ^ 2 * L ^ 3) / (3 * EI)) • unitVol4`. -/
theorem cantilever_tipLoad_virtualWork4D {L EI : ℝ} (B : ElasticBeam L EI)
    (hCant : IsCantilever B) (hMK : B.eq.M_K = 0) :
    beamVirtualWork4D B.eq B.comp = ((B.eq.S ^ 2 * L ^ 3) / (3 * EI)) • unitVol4 ∧
      (B.eq.S * B.comp.vK) • unitVol4 = ((B.eq.S ^ 2 * L ^ 3) / (3 * EI)) • unitVol4 := by
  have hcongr : Set.EqOn (fun x ↦ B.eq.M x * B.comp.κ x)
      (fun x ↦ (B.eq.S ^ 2 / EI) * (L - x) ^ 2) (Set.uIcc 0 L) := by
    intro x hx
    rw [Set.uIcc_of_le B.hL.le] at hx
    dsimp only
    rw [B.constitutive x hx, tipLoad_moment_eq B hMK hx]
    ring
  have hcont : ContinuousOn (fun x : ℝ ↦ (B.eq.S ^ 2 / EI) * (L - x) ^ 2) (Set.uIcc 0 L) :=
    (continuous_const.mul ((continuous_const.sub continuous_id).pow 2)).continuousOn
  have hanti : ∀ x ∈ Set.uIcc 0 L,
      HasDerivAt (fun t : ℝ ↦ -(B.eq.S ^ 2 / (3 * EI)) * (L - t) ^ 3)
        ((B.eq.S ^ 2 / EI) * (L - x) ^ 2) x := by
    intro x _
    have hsub : HasDerivAt (fun t : ℝ ↦ L - t) (0 - 1) x :=
      (hasDerivAt_const x L).sub (hasDerivAt_id x)
    have hpow : HasDerivAt (fun t : ℝ ↦ (L - t) ^ 3) (3 * (L - x) ^ (3 - 1) * (0 - 1)) x :=
      (hasDerivAt_pow 3 (L - x)).comp x hsub
    have hmul : HasDerivAt (fun t : ℝ ↦ -(B.eq.S ^ 2 / (3 * EI)) * (L - t) ^ 3)
        (-(B.eq.S ^ 2 / (3 * EI)) * (3 * (L - x) ^ (3 - 1) * (0 - 1))) x :=
      hpow.const_mul (-(B.eq.S ^ 2 / (3 * EI)))
    exact hmul.congr_deriv (by norm_num; ring)
  have hint : (∫ x in (0 : ℝ)..L, B.eq.M x * B.comp.κ x) =
      (B.eq.S ^ 2 * L ^ 3) / (3 * EI) := by
    rw [intervalIntegral.integral_congr hcongr,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hanti hcont.intervalIntegrable]
    ring
  have hvw : beamVirtualWork4D B.eq B.comp = ((B.eq.S ^ 2 * L ^ 3) / (3 * EI)) • unitVol4 := by
    rw [beamVirtualWork4D_eq, hint]
  refine ⟨hvw, ?_⟩
  have hpvw := beam_principle_of_virtual_work_4D B.eq B.comp
  rw [hvw] at hpvw
  have hext : B.eq.M_K * B.comp.θK + B.eq.M_J * B.comp.θJ +
      B.eq.S_K * B.comp.vK + B.eq.S_J * B.comp.vJ = B.eq.S * B.comp.vK := by
    rw [hMK, hCant.θJ_eq, hCant.vJ_eq, BeamEquilibrium.S_K_def]
    ring
  rwa [hext] at hpvw

/-- Tip deflection `v_K = S * L ^ 3 / (3 * EI)` and end slope `θ_K = S * L ^ 2 / (2 * EI)` of a
cantilever beam under a transverse tip load `S`. -/
theorem cantilever_tipLoad_deflection {L EI : ℝ} (B : ElasticBeam L EI)
    (hCant : IsCantilever B) (hMK : B.eq.M_K = 0) :
    B.comp.vK = B.eq.S * L ^ 3 / (3 * EI) ∧ B.comp.θK = B.eq.S * L ^ 2 / (2 * EI) := by
  have hθK : B.comp.θK = B.eq.S * L ^ 2 / (2 * EI) := by
    rw [BeamCompatibility.θK_def, tipLoad_slope_at B hCant hMK (Set.right_mem_Icc.2 B.hL.le)]
    ring
  refine ⟨?_, hθK⟩
  have hderiv : ∀ x ∈ Set.uIcc 0 L,
      HasDerivAt B.comp.v (B.eq.S * (2 * L * x - x ^ 2) / (2 * EI)) x := by
    intro x hx
    rw [Set.uIcc_of_le B.hL.le] at hx
    have hθ : B.comp.θ x = B.eq.S * (2 * L * x - x ^ 2) / (2 * EI) :=
      tipLoad_slope_at B hCant hMK hx
    exact hθ ▸ B.comp.hasDeriv_v x hx
  have hcont : ContinuousOn (fun x : ℝ ↦ B.eq.S * (2 * L * x - x ^ 2) / (2 * EI))
      (Set.uIcc 0 L) :=
    ((continuous_const.mul ((continuous_const.mul continuous_id).sub
      (continuous_id.pow 2))).div_const (2 * EI)).continuousOn
  have hftc : (∫ x in (0 : ℝ)..L, B.eq.S * (2 * L * x - x ^ 2) / (2 * EI)) =
      B.comp.v L - B.comp.v 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
  have hanti : ∀ x ∈ Set.uIcc 0 L,
      HasDerivAt (fun t : ℝ ↦ B.eq.S * (3 * L * t ^ 2 - t ^ 3) / (6 * EI))
        (B.eq.S * (2 * L * x - x ^ 2) / (2 * EI)) x := by
    intro x _
    have h1 : HasDerivAt (fun t : ℝ ↦ 3 * L * t ^ 2 - t ^ 3)
        (3 * L * (2 * x ^ (2 - 1)) - 3 * x ^ (3 - 1)) x :=
      ((hasDerivAt_pow 2 x).const_mul (3 * L)).sub (hasDerivAt_pow 3 x)
    have h2 : HasDerivAt (fun t : ℝ ↦ B.eq.S * (3 * L * t ^ 2 - t ^ 3) / (6 * EI))
        (B.eq.S * (3 * L * (2 * x ^ (2 - 1)) - 3 * x ^ (3 - 1)) / (6 * EI)) x :=
      (h1.const_mul B.eq.S).div_const (6 * EI)
    exact h2.congr_deriv (by norm_num; ring)
  have hint : (∫ x in (0 : ℝ)..L, B.eq.S * (2 * L * x - x ^ 2) / (2 * EI)) =
      B.eq.S * L ^ 3 / (3 * EI) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hanti hcont.intervalIntegrable]
    ring
  rw [BeamCompatibility.vK_def]
  have hv0 : B.comp.v 0 = 0 := hCant.v_zero
  linarith

/-- Explicit cubic-polynomial Euler-Bernoulli cantilever witness inhabiting `ElasticBeam L EI`
under a transverse tip load `S`. -/
noncomputable def cantileverTipLoadBeam (L EI S : ℝ) (hL : 0 < L) (hEI : 0 < EI) :
    ElasticBeam L EI where
  hL := hL
  hEI := hEI
  eq := BeamEquilibrium.ofShearMoment hL.le S (-S * L)
  comp :=
    { hL := hL.le
      v := fun x ↦ S * (3 * L * x ^ 2 - x ^ 3) / (6 * EI)
      θ := fun x ↦ S * (2 * L * x - x ^ 2) / (2 * EI)
      κ := fun x ↦ S * (L - x) / EI
      hasDeriv_v := fun x _ ↦ by
        have h1 : HasDerivAt (fun t : ℝ ↦ 3 * L * t ^ 2 - t ^ 3)
            (3 * L * (2 * x ^ (2 - 1)) - 3 * x ^ (3 - 1)) x :=
          ((hasDerivAt_pow 2 x).const_mul (3 * L)).sub (hasDerivAt_pow 3 x)
        have h2 : HasDerivAt (fun t : ℝ ↦ S * (3 * L * t ^ 2 - t ^ 3) / (6 * EI))
            (S * (3 * L * (2 * x ^ (2 - 1)) - 3 * x ^ (3 - 1)) / (6 * EI)) x :=
          (h1.const_mul S).div_const (6 * EI)
        exact h2.congr_deriv (by norm_num; ring)
      hasDeriv_θ := fun x _ ↦ by
        have h1 : HasDerivAt (fun t : ℝ ↦ 2 * L * t - t ^ 2)
            (2 * L * 1 - 2 * x ^ (2 - 1)) x :=
          ((hasDerivAt_id x).const_mul (2 * L)).sub (hasDerivAt_pow 2 x)
        have h2 : HasDerivAt (fun t : ℝ ↦ S * (2 * L * t - t ^ 2) / (2 * EI))
            (S * (2 * L * 1 - 2 * x ^ (2 - 1)) / (2 * EI)) x :=
          (h1.const_mul S).div_const (2 * EI)
        exact h2.congr_deriv (by norm_num; ring)
      cont_κ :=
        ((continuous_const.mul (continuous_const.sub continuous_id)).div_const EI).continuousOn }
  constitutive := fun x _ ↦ by
    simp only [BeamEquilibrium.ofShearMoment_M]
    ring

@[simp]
theorem cantileverTipLoadBeam_eq_S (L EI S : ℝ) (hL : 0 < L) (hEI : 0 < EI) :
    (cantileverTipLoadBeam L EI S hL hEI).eq.S = S :=
  rfl

@[simp]
theorem cantileverTipLoadBeam_eq_M_J (L EI S : ℝ) (hL : 0 < L) (hEI : 0 < EI) :
    (cantileverTipLoadBeam L EI S hL hEI).eq.M_J = -S * L :=
  rfl

@[simp]
theorem cantileverTipLoadBeam_eq_M_K (L EI S : ℝ) (hL : 0 < L) (hEI : 0 < EI) :
    (cantileverTipLoadBeam L EI S hL hEI).eq.M_K = 0 := by
  simp [cantileverTipLoadBeam]

@[simp]
theorem cantileverTipLoadBeam_eq_M (L EI S x : ℝ) (hL : 0 < L) (hEI : 0 < EI) :
    (cantileverTipLoadBeam L EI S hL hEI).eq.M x = S * (L - x) := by
  simp [cantileverTipLoadBeam]
  ring

@[simp]
theorem cantileverTipLoadBeam_comp_v (L EI S x : ℝ) (hL : 0 < L) (hEI : 0 < EI) :
    (cantileverTipLoadBeam L EI S hL hEI).comp.v x = S * (3 * L * x ^ 2 - x ^ 3) / (6 * EI) :=
  rfl

@[simp]
theorem cantileverTipLoadBeam_comp_θ (L EI S x : ℝ) (hL : 0 < L) (hEI : 0 < EI) :
    (cantileverTipLoadBeam L EI S hL hEI).comp.θ x = S * (2 * L * x - x ^ 2) / (2 * EI) :=
  rfl

@[simp]
theorem cantileverTipLoadBeam_comp_κ (L EI S x : ℝ) (hL : 0 < L) (hEI : 0 < EI) :
    (cantileverTipLoadBeam L EI S hL hEI).comp.κ x = S * (L - x) / EI :=
  rfl

/-- Verification that the tip-load beam witness `cantileverTipLoadBeam` satisfies the cantilever
boundary condition. -/
theorem cantileverTipLoadBeam_isCantilever (L EI S : ℝ) (hL : 0 < L) (hEI : 0 < EI) :
    IsCantilever (cantileverTipLoadBeam L EI S hL hEI) := by
  simp [isCantilever_iff]

/-- Counterexample demonstrating that a uniform unit cantilever under unit transverse tip load has
tip deflection `v_K = 1 / 3` rather than `S L^3 / EI = 1`. -/
theorem cantilever_tipLoad_erratum_counterexample :
    let B := cantileverTipLoadBeam 1 1 1 zero_lt_one zero_lt_one
    IsCantilever B ∧ B.eq.M_K = 0 ∧ B.eq.S = 1 ∧ B.comp.vK = 1 / 3 ∧
      B.comp.vK ≠ B.eq.S * (1 : ℝ) ^ 3 / 1 := by
  intro B
  have hvK : B.comp.vK = 1 / 3 := by
    rw [BeamCompatibility.vK_def]
    simp [B]
    norm_num
  have hS : B.eq.S = 1 := rfl
  refine ⟨cantileverTipLoadBeam_isCantilever 1 1 1 zero_lt_one zero_lt_one,
    cantileverTipLoadBeam_eq_M_K 1 1 1 zero_lt_one zero_lt_one, hS, hvK, ?_⟩
  rw [hvK, hS]
  norm_num

/-! ### 2. The Rigidly-Jointed Γ Frame -/

/-- Rigidly-jointed planar $\Gamma$ frame consisting of a clamped vertical column of height `H`
and a horizontal beam of span `L` joined rigidly at the corner with zero vertical joint
settlement and continuous slope across the corner joint. -/
@[ext]
structure GammaFrame (H L EI : ℝ) where
  /-- Positivity of column height `H`. -/
  hH : 0 < H
  /-- Positivity of horizontal beam span `L`. -/
  hL : 0 < L
  /-- Positivity of flexural rigidity `EI`. -/
  hEI : 0 < EI
  /-- Vertical column member on `[0, H]`. -/
  col : ElasticBeam H EI
  /-- Horizontal beam member on `[0, L]`. -/
  beam : ElasticBeam L EI
  /-- Clamped base boundary condition at the bottom of the column. -/
  colClamped : IsCantilever col
  /-- Zero vertical displacement at the corner joint. -/
  jointVerticalZero : beam.comp.vJ = 0
  /-- Rigid-joint rotation continuity equating beam start slope and column top slope. -/
  jointSlopeEq : beam.comp.θJ = col.comp.θK

/-- Virtual equilibrium system on the column of height `H` induced by a unit vertical virtual
load at the tip of the horizontal beam of span `L`: zero shear and constant bending moment `L`. -/
def gammaVirtualColEq (H L : ℝ) (hH : 0 ≤ H) : BeamEquilibrium H :=
  BeamEquilibrium.ofShearMoment hH 0 (-L)

theorem gammaVirtualColEq_def (H L : ℝ) (hH : 0 ≤ H) :
    gammaVirtualColEq H L hH = BeamEquilibrium.ofShearMoment hH 0 (-L) :=
  rfl

@[simp]
theorem gammaVirtualColEq_S (H L : ℝ) (hH : 0 ≤ H) :
    (gammaVirtualColEq H L hH).S = 0 :=
  rfl

@[simp]
theorem gammaVirtualColEq_M_J (H L : ℝ) (hH : 0 ≤ H) :
    (gammaVirtualColEq H L hH).M_J = -L :=
  rfl

@[simp]
theorem gammaVirtualColEq_M_K (H L : ℝ) (hH : 0 ≤ H) :
    (gammaVirtualColEq H L hH).M_K = L := by
  simp [gammaVirtualColEq_def]

@[simp]
theorem gammaVirtualColEq_M (H L x : ℝ) (hH : 0 ≤ H) :
    (gammaVirtualColEq H L hH).M x = L := by
  simp [gammaVirtualColEq_def]

/-- Virtual equilibrium system on the horizontal beam of span `L` induced by a unit vertical
virtual load at its tip: unit shear `S = 1`, base moment `M_J = -L`, and zero tip moment. -/
def gammaVirtualBeamEq (L : ℝ) (hL : 0 ≤ L) : BeamEquilibrium L :=
  BeamEquilibrium.ofShearMoment hL 1 (-L)

theorem gammaVirtualBeamEq_def (L : ℝ) (hL : 0 ≤ L) :
    gammaVirtualBeamEq L hL = BeamEquilibrium.ofShearMoment hL 1 (-L) :=
  rfl

@[simp]
theorem gammaVirtualBeamEq_S (L : ℝ) (hL : 0 ≤ L) :
    (gammaVirtualBeamEq L hL).S = 1 :=
  rfl

@[simp]
theorem gammaVirtualBeamEq_M_J (L : ℝ) (hL : 0 ≤ L) :
    (gammaVirtualBeamEq L hL).M_J = -L :=
  rfl

@[simp]
theorem gammaVirtualBeamEq_M_K (L : ℝ) (hL : 0 ≤ L) :
    (gammaVirtualBeamEq L hL).M_K = 0 := by
  simp [gammaVirtualBeamEq_def]

@[simp]
theorem gammaVirtualBeamEq_M (L x : ℝ) (hL : 0 ≤ L) :
    (gammaVirtualBeamEq L hL).M x = L - x := by
  simp [gammaVirtualBeamEq_def]

/-- Total 4D internal virtual work of a $\Gamma$ frame under the unit vertical tip-load virtual
equilibrium system, summed over the vertical column and horizontal beam. -/
noncomputable def gammaFrameVirtualWork4D {H L EI : ℝ} (G : GammaFrame H L EI) : Ext4 :=
  beamVirtualWork4D (gammaVirtualColEq H L G.hH.le) G.col.comp +
    beamVirtualWork4D (gammaVirtualBeamEq L G.hL.le) G.beam.comp

theorem gammaFrameVirtualWork4D_def {H L EI : ℝ} (G : GammaFrame H L EI) :
    gammaFrameVirtualWork4D G =
      beamVirtualWork4D (gammaVirtualColEq H L G.hH.le) G.col.comp +
        beamVirtualWork4D (gammaVirtualBeamEq L G.hL.le) G.beam.comp :=
  rfl

/-- Principle of Virtual Work for the $\Gamma$ frame: member-by-member integration by parts cancels
the internal corner-joint rotation work `+L * col.comp.θK` and `-L * beam.comp.θJ`, leaving the
tip deflection `G.beam.comp.vK • unitVol4`. -/
theorem gammaFrame_virtualWork4D_eq_tipDeflection {H L EI : ℝ} (G : GammaFrame H L EI) :
    gammaFrameVirtualWork4D G = G.beam.comp.vK • unitVol4 := by
  have hcol := (beam_principle_of_virtual_work_4D
    (gammaVirtualColEq H L G.hH.le) G.col.comp).symm
  have hbeam := (beam_principle_of_virtual_work_4D
    (gammaVirtualBeamEq L G.hL.le) G.beam.comp).symm
  have hcol_eval : beamVirtualWork4D (gammaVirtualColEq H L G.hH.le) G.col.comp =
      (L * G.col.comp.θK) • unitVol4 := by
    rw [hcol]
    congr 1
    have hSJ : (gammaVirtualColEq H L G.hH.le).S_J = 0 := by
      simp [BeamEquilibrium.S_J_def]
    have hSK : (gammaVirtualColEq H L G.hH.le).S_K = 0 := by
      simp [BeamEquilibrium.S_K_def]
    rw [gammaVirtualColEq_M_K, G.colClamped.θJ_eq, G.colClamped.vJ_eq, hSJ, hSK]
    ring
  have hbeam_eval : beamVirtualWork4D (gammaVirtualBeamEq L G.hL.le) G.beam.comp =
      (-L * G.beam.comp.θJ + G.beam.comp.vK) • unitVol4 := by
    rw [hbeam]
    congr 1
    have hSK : (gammaVirtualBeamEq L G.hL.le).S_K = 1 := by
      simp [BeamEquilibrium.S_K_def]
    rw [gammaVirtualBeamEq_M_K, gammaVirtualBeamEq_M_J, hSK, G.jointVerticalZero]
    ring
  rw [gammaFrameVirtualWork4D_def, hcol_eval, hbeam_eval, ← add_smul, G.jointSlopeEq]
  congr 1
  ring

/-- Column contribution to the 4D virtual work of an arbitrary statically equilibrated $\Gamma$
frame under a vertical tip load `F`: the cuboid volume `(F * L / EI) * L * H` equals
`(F * L ^ 2 * H / EI) • unitVol4`. -/
theorem gammaFrame_tipLoad_colVirtualWork4D {H L EI : ℝ} (G : GammaFrame H L EI) (F : ℝ)
    (hColS : G.col.eq.S = 0) (hCornerM : G.col.eq.M_K + G.beam.eq.M_J = 0)
    (hBeamS : G.beam.eq.S = F) (hBeamMK : G.beam.eq.M_K = 0) :
    beamVirtualWork4D (gammaVirtualColEq H L G.hH.le) G.col.comp =
      (F * L ^ 2 * H / EI) • unitVol4 := by
  have hBeamML : G.beam.eq.M L = -G.beam.eq.M_J - G.beam.eq.S * L :=
    G.beam.eq.M_eq L (Set.right_mem_Icc.2 G.hL.le)
  rw [G.beam.eq.M_K_eq, hBeamMK, hBeamS] at hBeamML
  have hColMK : G.col.eq.M_K = F * L := by
    linarith
  have hcongr : Set.EqOn
      (fun x ↦ (gammaVirtualColEq H L G.hH.le).M x * G.col.comp.κ x)
      (fun _ ↦ F * L ^ 2 / EI) (Set.uIcc 0 H) := by
    intro x hx
    rw [Set.uIcc_of_le G.hH.le] at hx
    dsimp only
    rw [gammaVirtualColEq_M, G.col.constitutive x hx, endMoment_moment_eq G.col hColS hx, hColMK]
    ring
  have hint : (∫ x in (0 : ℝ)..H, (gammaVirtualColEq H L G.hH.le).M x * G.col.comp.κ x) =
      F * L ^ 2 * H / EI := by
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const, sub_zero,
      smul_eq_mul]
    ring
  rw [beamVirtualWork4D_eq, hint]

/-- Horizontal-beam contribution to the 4D virtual work of an arbitrary $\Gamma$ frame under a
vertical tip load `F`: the pyramid volume `(1 / 3) * (F * L / EI) * L * L` equals
`(F * L ^ 3 / (3 * EI)) • unitVol4`. -/
theorem gammaFrame_tipLoad_beamVirtualWork4D {H L EI : ℝ} (G : GammaFrame H L EI) (F : ℝ)
    (hBeamS : G.beam.eq.S = F) (hBeamMK : G.beam.eq.M_K = 0) :
    beamVirtualWork4D (gammaVirtualBeamEq L G.hL.le) G.beam.comp =
      (F * L ^ 3 / (3 * EI)) • unitVol4 := by
  have hcongr : Set.EqOn
      (fun x ↦ (gammaVirtualBeamEq L G.hL.le).M x * G.beam.comp.κ x)
      (fun x ↦ (F / EI) * (L - x) ^ 2) (Set.uIcc 0 L) := by
    intro x hx
    rw [Set.uIcc_of_le G.hL.le] at hx
    dsimp only
    rw [gammaVirtualBeamEq_M, G.beam.constitutive x hx, tipLoad_moment_eq G.beam hBeamMK hx,
      hBeamS]
    ring
  have hcont : ContinuousOn (fun x : ℝ ↦ (F / EI) * (L - x) ^ 2) (Set.uIcc 0 L) :=
    (continuous_const.mul ((continuous_const.sub continuous_id).pow 2)).continuousOn
  have hanti : ∀ x ∈ Set.uIcc 0 L,
      HasDerivAt (fun t : ℝ ↦ -(F / (3 * EI)) * (L - t) ^ 3)
        ((F / EI) * (L - x) ^ 2) x := by
    intro x _
    have hsub : HasDerivAt (fun t : ℝ ↦ L - t) (0 - 1) x :=
      (hasDerivAt_const x L).sub (hasDerivAt_id x)
    have hpow : HasDerivAt (fun t : ℝ ↦ (L - t) ^ 3) (3 * (L - x) ^ (3 - 1) * (0 - 1)) x :=
      (hasDerivAt_pow 3 (L - x)).comp x hsub
    have hmul : HasDerivAt (fun t : ℝ ↦ -(F / (3 * EI)) * (L - t) ^ 3)
        (-(F / (3 * EI)) * (3 * (L - x) ^ (3 - 1) * (0 - 1))) x :=
      hpow.const_mul (-(F / (3 * EI)))
    exact hmul.congr_deriv (by norm_num; ring)
  have hint : (∫ x in (0 : ℝ)..L, (gammaVirtualBeamEq L G.hL.le).M x * G.beam.comp.κ x) =
      F * L ^ 3 / (3 * EI) := by
    rw [intervalIntegral.integral_congr hcongr,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hanti hcont.intervalIntegrable]
    ring
  rw [beamVirtualWork4D_eq, hint]

/-- Total 4D internal virtual work of an arbitrary statically equilibrated $\Gamma$ frame under a
vertical tip load `F`, obtained by summing the column cuboid and beam pyramid volumes. -/
theorem gammaFrame_tipLoad_virtualWork4D {H L EI : ℝ} (G : GammaFrame H L EI) (F : ℝ)
    (hColS : G.col.eq.S = 0) (hCornerM : G.col.eq.M_K + G.beam.eq.M_J = 0)
    (hBeamS : G.beam.eq.S = F) (hBeamMK : G.beam.eq.M_K = 0) :
    gammaFrameVirtualWork4D G = (F * L ^ 2 / EI * (H + L / 3)) • unitVol4 := by
  rw [gammaFrameVirtualWork4D_def,
    gammaFrame_tipLoad_colVirtualWork4D G F hColS hCornerM hBeamS hBeamMK,
    gammaFrame_tipLoad_beamVirtualWork4D G F hBeamS hBeamMK, ← add_smul]
  congr 1
  ring

/-- Force-Method tip deflection `v_K = F * L ^ 2 / EI * (H + L / 3)` of an arbitrary statically
equilibrated $\Gamma$ frame under a vertical tip load `F`, derived directly by equating external
and internal 4D virtual work. -/
theorem gammaFrame_tipLoad_deflection {H L EI : ℝ} (G : GammaFrame H L EI) (F : ℝ)
    (hColS : G.col.eq.S = 0) (hCornerM : G.col.eq.M_K + G.beam.eq.M_J = 0)
    (hBeamS : G.beam.eq.S = F) (hBeamMK : G.beam.eq.M_K = 0) :
    G.beam.comp.vK = F * L ^ 2 / EI * (H + L / 3) := by
  have heq : G.beam.comp.vK • unitVol4 = (F * L ^ 2 / EI * (H + L / 3)) • unitVol4 := by
    rw [← gammaFrame_virtualWork4D_eq_tipDeflection G,
      gammaFrame_tipLoad_virtualWork4D G F hColS hCornerM hBeamS hBeamMK]
  have hcoeff := congrArg vol4Coeff heq
  rwa [vol4Coeff_smul_unitVol4, vol4Coeff_smul_unitVol4] at hcoeff

/-- Explicit loaded $\Gamma$ frame witness carrying a vertical tip load `F` at the free end of
the horizontal beam. -/
noncomputable def gammaFrameUnderTipLoad (H L EI F : ℝ)
    (hH : 0 < H) (hL : 0 < L) (hEI : 0 < EI) : GammaFrame H L EI where
  hH := hH
  hL := hL
  hEI := hEI
  col := cantileverEndMomentBeam H EI (F * L) hH hEI
  beam :=
    { hL := hL
      hEI := hEI
      eq := BeamEquilibrium.ofShearMoment hL.le F (-F * L)
      comp :=
        { hL := hL.le
          v := fun x ↦ (F * H * L / EI) * x + F * (3 * L * x ^ 2 - x ^ 3) / (6 * EI)
          θ := fun x ↦ F * H * L / EI + F * (2 * L * x - x ^ 2) / (2 * EI)
          κ := fun x ↦ F * (L - x) / EI
          hasDeriv_v := fun x _ ↦ by
            have h0 : HasDerivAt (fun t : ℝ ↦ (F * H * L / EI) * t) (F * H * L / EI) x := by
              simpa using (hasDerivAt_id x).const_mul (F * H * L / EI)
            have h1 : HasDerivAt (fun t : ℝ ↦ 3 * L * t ^ 2 - t ^ 3)
                (3 * L * (2 * x ^ (2 - 1)) - 3 * x ^ (3 - 1)) x :=
              ((hasDerivAt_pow 2 x).const_mul (3 * L)).sub (hasDerivAt_pow 3 x)
            have h2 : HasDerivAt (fun t : ℝ ↦ F * (3 * L * t ^ 2 - t ^ 3) / (6 * EI))
                (F * (3 * L * (2 * x ^ (2 - 1)) - 3 * x ^ (3 - 1)) / (6 * EI)) x :=
              (h1.const_mul F).div_const (6 * EI)
            exact (h0.add h2).congr_deriv (by norm_num; ring)
          hasDeriv_θ := fun x _ ↦ by
            have h1 : HasDerivAt (fun t : ℝ ↦ 2 * L * t - t ^ 2)
                (2 * L * 1 - 2 * x ^ (2 - 1)) x :=
              ((hasDerivAt_id x).const_mul (2 * L)).sub (hasDerivAt_pow 2 x)
            have h2 : HasDerivAt
                (fun t : ℝ ↦ F * H * L / EI + F * (2 * L * t - t ^ 2) / (2 * EI))
                (0 + F * (2 * L * 1 - 2 * x ^ (2 - 1)) / (2 * EI)) x :=
              (hasDerivAt_const x (F * H * L / EI)).add ((h1.const_mul F).div_const (2 * EI))
            exact h2.congr_deriv (by norm_num; ring)
          cont_κ :=
            ((continuous_const.mul
              (continuous_const.sub continuous_id)).div_const EI).continuousOn }
      constitutive := fun x _ ↦ by
        simp only [BeamEquilibrium.ofShearMoment_M]
        ring }
  colClamped := cantileverEndMomentBeam_isCantilever H EI (F * L) hH hEI
  jointVerticalZero := by
    simp [BeamCompatibility.vJ_def]
  jointSlopeEq := by
    simp [BeamCompatibility.θJ_def, BeamCompatibility.θK_def]
    ring

@[simp]
theorem gammaFrameUnderTipLoad_col (H L EI F : ℝ) (hH : 0 < H) (hL : 0 < L) (hEI : 0 < EI) :
    (gammaFrameUnderTipLoad H L EI F hH hL hEI).col =
      cantileverEndMomentBeam H EI (F * L) hH hEI :=
  rfl

@[simp]
theorem gammaFrameUnderTipLoad_beam_eq_S (H L EI F : ℝ)
    (hH : 0 < H) (hL : 0 < L) (hEI : 0 < EI) :
    (gammaFrameUnderTipLoad H L EI F hH hL hEI).beam.eq.S = F :=
  rfl

@[simp]
theorem gammaFrameUnderTipLoad_beam_eq_M_J (H L EI F : ℝ)
    (hH : 0 < H) (hL : 0 < L) (hEI : 0 < EI) :
    (gammaFrameUnderTipLoad H L EI F hH hL hEI).beam.eq.M_J = -F * L :=
  rfl

@[simp]
theorem gammaFrameUnderTipLoad_beam_eq_M_K (H L EI F : ℝ)
    (hH : 0 < H) (hL : 0 < L) (hEI : 0 < EI) :
    (gammaFrameUnderTipLoad H L EI F hH hL hEI).beam.eq.M_K = 0 := by
  simp [gammaFrameUnderTipLoad]

@[simp]
theorem gammaFrameUnderTipLoad_beam_eq_M (H L EI F x : ℝ)
    (hH : 0 < H) (hL : 0 < L) (hEI : 0 < EI) :
    (gammaFrameUnderTipLoad H L EI F hH hL hEI).beam.eq.M x = F * (L - x) := by
  simp [gammaFrameUnderTipLoad]
  ring

@[simp]
theorem gammaFrameUnderTipLoad_beam_comp_v (H L EI F x : ℝ)
    (hH : 0 < H) (hL : 0 < L) (hEI : 0 < EI) :
    (gammaFrameUnderTipLoad H L EI F hH hL hEI).beam.comp.v x =
      (F * H * L / EI) * x + F * (3 * L * x ^ 2 - x ^ 3) / (6 * EI) :=
  rfl

@[simp]
theorem gammaFrameUnderTipLoad_beam_comp_θ (H L EI F x : ℝ)
    (hH : 0 < H) (hL : 0 < L) (hEI : 0 < EI) :
    (gammaFrameUnderTipLoad H L EI F hH hL hEI).beam.comp.θ x =
      F * H * L / EI + F * (2 * L * x - x ^ 2) / (2 * EI) :=
  rfl

@[simp]
theorem gammaFrameUnderTipLoad_beam_comp_κ (H L EI F x : ℝ)
    (hH : 0 < H) (hL : 0 < L) (hEI : 0 < EI) :
    (gammaFrameUnderTipLoad H L EI F hH hL hEI).beam.comp.κ x = F * (L - x) / EI :=
  rfl

/-- Verification that the explicit loaded $\Gamma$ frame witness `gammaFrameUnderTipLoad`
satisfies all four static equilibrium hypotheses of the Force Method. -/
theorem gammaFrameUnderTipLoad_hypotheses (H L EI F : ℝ)
    (hH : 0 < H) (hL : 0 < L) (hEI : 0 < EI) :
    let G := gammaFrameUnderTipLoad H L EI F hH hL hEI
    G.col.eq.S = 0 ∧ G.col.eq.M_K + G.beam.eq.M_J = 0 ∧
      G.beam.eq.S = F ∧ G.beam.eq.M_K = 0 := by
  intro G
  refine ⟨by simp [G], by simp [G], by simp [G], by simp [G]⟩

/-- Tip deflection `v_K = F * L ^ 2 / EI * (H + L / 3)` of the loaded $\Gamma$ frame. -/
theorem gammaFrameUnderTipLoad_tipDeflection (H L EI F : ℝ)
    (hH : 0 < H) (hL : 0 < L) (hEI : 0 < EI) :
    (gammaFrameUnderTipLoad H L EI F hH hL hEI).beam.comp.vK =
      F * L ^ 2 / EI * (H + L / 3) := by
  rw [BeamCompatibility.vK_def, gammaFrameUnderTipLoad_beam_comp_v]
  ring

/-- 4D virtual work evaluation for the loaded $\Gamma$ frame under a unit virtual tip load. -/
theorem gammaFrameUnderTipLoad_virtualWork4D (H L EI F : ℝ)
    (hH : 0 < H) (hL : 0 < L) (hEI : 0 < EI) :
    gammaFrameVirtualWork4D (gammaFrameUnderTipLoad H L EI F hH hL hEI) =
      (F * L ^ 2 / EI * (H + L / 3)) • unitVol4 := by
  rw [gammaFrame_virtualWork4D_eq_tipDeflection, gammaFrameUnderTipLoad_tipDeflection]

/-! ### 3. General Rigid-Jointed 3D Frame Principle of Virtual Work -/

/-- Rigid-jointed 3D frame graph with vertex set `V` embedded in physical 3-space `E3` and
directed member set `E` with source `src` and destination `dst`. -/
@[ext]
structure Frame3D (V E : Type*) where
  /-- Spatial position vector of each joint in `E3`. -/
  pos : V → E3
  /-- Source joint of each frame member. -/
  src : E → V
  /-- Destination joint of each frame member. -/
  dst : E → V

/-- Lever-arm vector `pos (src e) - pos (dst e)` of member `e` in a 3D frame. -/
noncomputable def Frame3D.barVec {V E : Type*} (Γ : Frame3D V E) (e : E) : E3 :=
  Γ.pos (Γ.src e) - Γ.pos (Γ.dst e)

@[simp]
theorem Frame3D.barVec_def {V E : Type*} (Γ : Frame3D V E) (e : E) :
    Γ.barVec e = Γ.pos (Γ.src e) - Γ.pos (Γ.dst e) :=
  rfl

/-- Static equilibrium of a rigid-jointed 3D frame `Γ`: each member satisfies bar moment
transport across `Γ.barVec e`, and nodal forces and moments balance at every joint `v`. -/
@[ext]
structure FrameEquilibrium {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] (Γ : Frame3D V E) where
  /-- External force applied at each joint `v`. -/
  extForce : V → E3
  /-- External moment applied at each joint `v`. -/
  extMoment : V → E3
  /-- Internal force carried by each member `e`. -/
  barForce : E → E3
  /-- Member end moment at the source joint `Γ.src e`. -/
  barMomentSrc : E → E3
  /-- Member end moment at the destination joint `Γ.dst e`. -/
  barMomentDst : E → E3
  /-- Moment equilibrium along each member `e` across lever arm `Γ.barVec e`. -/
  barEq : ∀ e : E, IsBarEquilibrium (barForce e) (barMomentSrc e) (barMomentDst e) (Γ.barVec e)
  /-- Nodal force balance at each joint `v`. -/
  nodeForceEq : ∀ v : V,
    extForce v + (∑ e ∈ Finset.univ.filter (fun e ↦ Γ.src e = v), barForce e) -
      (∑ e ∈ Finset.univ.filter (fun e ↦ Γ.dst e = v), barForce e) = 0
  /-- Nodal moment balance at each joint `v`. -/
  nodeMomentEq : ∀ v : V,
    extMoment v + (∑ e ∈ Finset.univ.filter (fun e ↦ Γ.src e = v), barMomentSrc e) -
      (∑ e ∈ Finset.univ.filter (fun e ↦ Γ.dst e = v), barMomentDst e) = 0

private theorem stressBivector_sub (F₁ M₁ F₂ M₂ : E3) :
    stressBivector (F₁ - F₂) (M₁ - M₂) = stressBivector F₁ M₁ - stressBivector F₂ M₂ := by
  rw [stressBivector_def, stressBivector_def, stressBivector_def, map_sub, map_sub]
  abel

private theorem stressBivector_sum {ι : Type*} (s : Finset ι) (F M : ι → E3) :
    stressBivector (∑ i ∈ s, F i) (∑ i ∈ s, M i) =
      ∑ i ∈ s, stressBivector (F i) (M i) := by
  rw [stressBivector_def, map_sum, map_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [stressBivector_def]

private theorem sum_filter_eq_sum {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    (g : E → V) (h : E → Ext4) :
    (∑ v : V, ∑ e ∈ Finset.univ.filter (fun e ↦ g e = v), h e) = ∑ e : E, h e := by
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  simp

/-- General 4D Principle of Virtual Work for a rigid-jointed 3D frame: the total external virtual
work of nodal forces and moments equals the sum over all members of the internal end-work
difference between destination and source joints. -/
theorem frame3D_virtualWork4D_eq {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] {Γ : Frame3D V E} (eq : FrameEquilibrium Γ)
    (θ u : V → E3) :
    ∑ v : V, stressBivector (eq.extForce v) (eq.extMoment v) * dispBivector (θ v) (u v) =
      ∑ e : E,
        (stressBivector (eq.barForce e) (eq.barMomentDst e) *
          dispBivector (θ (Γ.dst e)) (u (Γ.dst e)) -
         stressBivector (eq.barForce e) (eq.barMomentSrc e) *
          dispBivector (θ (Γ.src e)) (u (Γ.src e))) := by
  have hnode : ∀ v : V,
      stressBivector (eq.extForce v) (eq.extMoment v) =
        (∑ e ∈ Finset.univ.filter (fun e ↦ Γ.dst e = v),
          stressBivector (eq.barForce e) (eq.barMomentDst e)) -
        (∑ e ∈ Finset.univ.filter (fun e ↦ Γ.src e = v),
          stressBivector (eq.barForce e) (eq.barMomentSrc e)) := by
    intro v
    have hF : eq.extForce v =
        (∑ e ∈ Finset.univ.filter (fun e ↦ Γ.dst e = v), eq.barForce e) -
        (∑ e ∈ Finset.univ.filter (fun e ↦ Γ.src e = v), eq.barForce e) :=
      eq_sub_of_add_eq (sub_eq_zero.mp (eq.nodeForceEq v))
    have hM : eq.extMoment v =
        (∑ e ∈ Finset.univ.filter (fun e ↦ Γ.dst e = v), eq.barMomentDst e) -
        (∑ e ∈ Finset.univ.filter (fun e ↦ Γ.src e = v), eq.barMomentSrc e) :=
      eq_sub_of_add_eq (sub_eq_zero.mp (eq.nodeMomentEq v))
    rw [hF, hM, stressBivector_sub, stressBivector_sum, stressBivector_sum]
  have hterm : ∀ v : V,
      stressBivector (eq.extForce v) (eq.extMoment v) * dispBivector (θ v) (u v) =
        (∑ e ∈ Finset.univ.filter (fun e ↦ Γ.dst e = v),
          stressBivector (eq.barForce e) (eq.barMomentDst e) *
            dispBivector (θ (Γ.dst e)) (u (Γ.dst e))) -
        (∑ e ∈ Finset.univ.filter (fun e ↦ Γ.src e = v),
          stressBivector (eq.barForce e) (eq.barMomentSrc e) *
            dispBivector (θ (Γ.src e)) (u (Γ.src e))) := by
    intro v
    rw [hnode v, sub_mul, Finset.sum_mul, Finset.sum_mul]
    refine congrArg₂ (· - ·) ?_ ?_
    · refine Finset.sum_congr rfl fun e he ↦ ?_
      have hv : Γ.dst e = v := (Finset.mem_filter.mp he).2
      rw [hv]
    · refine Finset.sum_congr rfl fun e he ↦ ?_
      have hv : Γ.src e = v := (Finset.mem_filter.mp he).2
      rw [hv]
  simp_rw [hterm, Finset.sum_sub_distrib, sum_filter_eq_sum]

/-- Under any global infinitesimal rigid-body motion `(θ₀, u₀)`, the total 4D virtual work of the
external nodal forces and moments on an equilibrated 3D frame vanishes identically. -/
theorem frame3D_rigidMotion_virtualWork4D_eq_zero {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] {Γ : Frame3D V E} (eq : FrameEquilibrium Γ)
    (θ₀ u₀ : E3) :
    ∑ v : V, stressBivector (eq.extForce v) (eq.extMoment v) *
      dispBivector θ₀ (u₀ - cross3 (Γ.pos v) θ₀) = 0 := by
  let θ : V → E3 := fun _ ↦ θ₀
  let u : V → E3 := fun v ↦ u₀ - cross3 (Γ.pos v) θ₀
  change ∑ v : V, stressBivector (eq.extForce v) (eq.extMoment v) * dispBivector (θ v) (u v) = 0
  rw [frame3D_virtualWork4D_eq eq θ u]
  refine Finset.sum_eq_zero fun e _ ↦ ?_
  have hKin : IsRigidBodyKinematics θ₀ (u (Γ.src e)) (u (Γ.dst e)) (Γ.barVec e) := by
    rw [isRigidBodyKinematics_def, Frame3D.barVec_def, cross3_sub_left]
    dsimp [u]
    abel
  have hinv := virtualWork4D_transport_invariant (eq.barEq e) hKin
  change stressBivector (eq.barForce e) (eq.barMomentDst e) *
      dispBivector θ₀ (u (Γ.dst e)) -
    stressBivector (eq.barForce e) (eq.barMomentSrc e) *
      dispBivector θ₀ (u (Γ.src e)) = 0
  rw [hinv, sub_self]

/-- Non-degenerate 3D spatial L-frame with 3 joints (`(0, 0, 0)`, `(1, 0, 0)`, `(1, 1, 0)`) and 2
orthogonal members along `b3 0` and `b3 1`. -/
noncomputable def spatialLFrame : Frame3D (Fin 3) (Fin 2) where
  pos := ![0, b3 0, b3 0 + b3 1]
  src := ![0, 1]
  dst := ![1, 2]

private theorem b3_apply (i j : Fin 3) : b3 i j = if j = i then 1 else 0 := by
  rw [b3_def, EuclideanSpace.basisFun_apply, PiLp.single_apply]

private theorem e3_eq_of_coord {u v : E3}
    (h0 : u 0 = v 0) (h1 : u 1 = v 1) (h2 : u 2 = v 2) : u = v := by
  ext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

private theorem cross3_coord0 (u v : E3) :
    cross3 u v 0 = u 1 * v 2 - u 2 * v 1 :=
  rfl

private theorem cross3_coord1 (u v : E3) :
    cross3 u v 1 = u 2 * v 0 - u 0 * v 2 :=
  rfl

private theorem cross3_coord2 (u v : E3) :
    cross3 u v 2 = u 0 * v 1 - u 1 * v 0 :=
  rfl

/-- Non-degenerate 3D static equilibrium state on `spatialLFrame` carrying non-zero 3D force
`(1, 2, 3)` and non-zero 3D moments at the free tip and clamped support. -/
noncomputable def spatialLFrameEquilibrium : FrameEquilibrium spatialLFrame :=
  let F : E3 := b3 0 + (2 : ℝ) • b3 1 + (3 : ℝ) • b3 2
  let M₀ : E3 := b3 0
  let M₁ : E3 := b3 0 + (3 : ℝ) • b3 1 - (2 : ℝ) • b3 2
  let M₂ : E3 := -(2 : ℝ) • b3 0 + (3 : ℝ) • b3 1 - b3 2
  { extForce := ![-F, 0, F]
    extMoment := ![-M₀, 0, M₂]
    barForce := ![F, F]
    barMomentSrc := ![M₀, M₁]
    barMomentDst := ![M₁, M₂]
    barEq := fun e ↦ by
      rw [isBarEquilibrium_def, Frame3D.barVec_def]
      fin_cases e
      · refine e3_eq_of_coord ?_ ?_ ?_
        · dsimp only
          rw [PiLp.add_apply, cross3_coord0]
          simp [spatialLFrame, F, M₀, M₁, b3_apply]
        · dsimp only
          rw [PiLp.add_apply, cross3_coord1]
          simp [spatialLFrame, F, M₀, M₁, b3_apply]
        · dsimp only
          rw [PiLp.add_apply, cross3_coord2]
          simp [spatialLFrame, F, M₀, M₁, b3_apply]
      · refine e3_eq_of_coord ?_ ?_ ?_
        · dsimp only
          rw [PiLp.add_apply, cross3_coord0]
          simp [spatialLFrame, F, M₁, M₂, b3_apply]
          norm_num
        · dsimp only
          rw [PiLp.add_apply, cross3_coord1]
          simp [spatialLFrame, F, M₁, M₂, b3_apply]
        · dsimp only
          rw [PiLp.add_apply, cross3_coord2]
          simp [spatialLFrame, F, M₁, M₂, b3_apply]
          norm_num
    nodeForceEq := fun v ↦ by
      fin_cases v
      · have hf1 : Finset.univ.filter (fun e : Fin 2 ↦ spatialLFrame.src e = 0) = {0} := by
          decide
        have hf2 : Finset.univ.filter (fun e : Fin 2 ↦ spatialLFrame.dst e = 0) = ∅ := by
          decide
        change -F + (∑ e ∈ Finset.univ.filter (fun e : Fin 2 ↦ spatialLFrame.src e = 0),
          ![F, F] e) - (∑ e ∈ Finset.univ.filter (fun e : Fin 2 ↦ spatialLFrame.dst e = 0),
          ![F, F] e) = 0
        rw [hf1, hf2]
        simp
      · have hf1 : Finset.univ.filter (fun e : Fin 2 ↦ spatialLFrame.src e = 1) = {1} := by
          decide
        have hf2 : Finset.univ.filter (fun e : Fin 2 ↦ spatialLFrame.dst e = 1) = {0} := by
          decide
        change 0 + (∑ e ∈ Finset.univ.filter (fun e : Fin 2 ↦ spatialLFrame.src e = 1),
          ![F, F] e) - (∑ e ∈ Finset.univ.filter (fun e : Fin 2 ↦ spatialLFrame.dst e = 1),
          ![F, F] e) = 0
        rw [hf1, hf2]
        simp
      · have hf1 : Finset.univ.filter (fun e : Fin 2 ↦ spatialLFrame.src e = 2) = ∅ := by
          decide
        have hf2 : Finset.univ.filter (fun e : Fin 2 ↦ spatialLFrame.dst e = 2) = {1} := by
          decide
        change F + (∑ e ∈ Finset.univ.filter (fun e : Fin 2 ↦ spatialLFrame.src e = 2),
          ![F, F] e) - (∑ e ∈ Finset.univ.filter (fun e : Fin 2 ↦ spatialLFrame.dst e = 2),
          ![F, F] e) = 0
        rw [hf1, hf2]
        simp
    nodeMomentEq := fun v ↦ by
      fin_cases v
      · have hf1 : Finset.univ.filter (fun e : Fin 2 ↦ spatialLFrame.src e = 0) = {0} := by
          decide
        have hf2 : Finset.univ.filter (fun e : Fin 2 ↦ spatialLFrame.dst e = 0) = ∅ := by
          decide
        change -M₀ + (∑ e ∈ Finset.univ.filter (fun e : Fin 2 ↦ spatialLFrame.src e = 0),
          ![M₀, M₁] e) - (∑ e ∈ Finset.univ.filter (fun e : Fin 2 ↦ spatialLFrame.dst e = 0),
          ![M₁, M₂] e) = 0
        rw [hf1, hf2]
        simp
      · have hf1 : Finset.univ.filter (fun e : Fin 2 ↦ spatialLFrame.src e = 1) = {1} := by
          decide
        have hf2 : Finset.univ.filter (fun e : Fin 2 ↦ spatialLFrame.dst e = 1) = {0} := by
          decide
        change 0 + (∑ e ∈ Finset.univ.filter (fun e : Fin 2 ↦ spatialLFrame.src e = 1),
          ![M₀, M₁] e) - (∑ e ∈ Finset.univ.filter (fun e : Fin 2 ↦ spatialLFrame.dst e = 1),
          ![M₁, M₂] e) = 0
        rw [hf1, hf2]
        simp
      · have hf1 : Finset.univ.filter (fun e : Fin 2 ↦ spatialLFrame.src e = 2) = ∅ := by
          decide
        have hf2 : Finset.univ.filter (fun e : Fin 2 ↦ spatialLFrame.dst e = 2) = {1} := by
          decide
        change M₂ + (∑ e ∈ Finset.univ.filter (fun e : Fin 2 ↦ spatialLFrame.src e = 2),
          ![M₀, M₁] e) - (∑ e ∈ Finset.univ.filter (fun e : Fin 2 ↦ spatialLFrame.dst e = 2),
          ![M₁, M₂] e) = 0
        rw [hf1, hf2]
        simp }

/-- Non-degeneracy witness confirming that `spatialLFrameEquilibrium` carries strictly non-zero 3D
applied tip force and tip moment. -/
theorem spatialLFrameEquilibrium_nondegenerate :
    spatialLFrameEquilibrium.extForce 2 ≠ 0 ∧ spatialLFrameEquilibrium.extMoment 2 ≠ 0 := by
  refine ⟨?_, ?_⟩
  · intro h
    have h0 := congrArg (fun v : E3 ↦ v 0) h
    simp [spatialLFrameEquilibrium, b3_apply] at h0
  · intro h
    have h0 := congrArg (fun v : E3 ↦ v 0) h
    simp [spatialLFrameEquilibrium, b3_apply] at h0

end Papers.arxiv_2603_16488
