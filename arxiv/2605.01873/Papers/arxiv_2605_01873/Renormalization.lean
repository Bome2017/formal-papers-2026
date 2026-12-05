module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rishad Shahmurov,
   "Threshold Decomposition of Vorticity Stretching and Palinstrophy",
   arXiv:2605.01873 (arXiv:2605.01873v3), https://arxiv.org/abs/2605.01873v3.
   Original paper copyright (c) 2026 Rishad Shahmurov, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md.
-/

public import Papers.arxiv_2605_01873.BeltramiWitness
public import Papers.arxiv_2605_01873.Defs
public import Papers.arxiv_2605_01873.StationaryLaw
public import Papers.arxiv_2605_01873.ThresholdMeasure

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Regular
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Exact Renormalization Covariance, Navier–Stokes Packet States, and Endpoint Alternative

Formalizes packet normalizations of three-dimensional Navier–Stokes velocity, pressure, vorticity,
and threshold-dissipation Radon measures, proves exact coordinate and measure renormalization
covariance across consecutive packets without commutator error, establishes strict positivity of the
viscous palinstrophy threshold measure and stationary Markov compactification on non-constant packet
sequences of the three-dimensional Chandrasekhar–Kendall Navier–Stokes solution, and derives the
conditional endpoint compactification alternative for `arXiv:2605.01873v3`.

## Main declarations
* `ThresholdPacket`, `ThresholdPacket.unit`, `packetCoord`, `packetVel`, `packetVelCM`,
  `packetPress`, `packetPressCM`, `packetPressClass`, `packetVorticity`, `vorticity_packetVel_eq`,
  `vorticityMag_packetVel_eq`, `isSmoothNavierStokesOn_packetVel`
* `transitionScale`, `transitionShift`, `transitionTimeShift`, `packetVel_transition`,
  `packetVelCM_transition`, `packetPress_transition`, `packetPressClass_transition`,
  `packetVorticity_transition`, `vorticity_packetVel_transition`
* `packetPhaseHomeo`, `transitionPhaseHomeo`, `packetPhaseHomeo_eq_trans`,
  `packetPhaseHomeo_eq_homeomorph_trans`, `packetMeasure`, `packetMeasure_transition`,
  `packetMeasure_transition_three_halves`, `packetThresholdMeasure`,
  `packetThresholdMeasure_transition`, `packetThresholdMeasure_transition_three_halves`,
  `renormRadonMeasure`, `packetThresholdRadonMeasure`, `packetThresholdRadonMeasure_transition`,
  `transitionDecoratedState`, `packetDecoratedState`, `packetDecoratedState_transition`
* `ambientThresholdMeasure_two_univ_pos_of_decay`, `ambientThresholdMeasure_ckVel_two_univ_pos`,
  `exists_compact_pos_ambientThresholdMeasure_ckVel`, `ckPacketDecoratedState`,
  `exists_stationary_markov_law_ckVel_packets`, `ckOscillatingPacket`,
  `exists_stationary_markov_law_ckVel_oscillating_packets`
* `conditional_endpoint_alternative_decoratedState`, `endpoint_four_way_alternative_decoratedState`

## Source correspondence
* `\label{prop:renorm-covariance}` — `ThresholdPacket`, `packetVel`, `packetPress`,
  `packetPressClass`, `packetVorticity`, `vorticity_packetVel_eq`, `packetVel_transition`,
  `packetPress_transition`, `packetPressClass_transition`, `packetVorticity_transition`,
  `packetPhaseHomeo`, `transitionPhaseHomeo`, `packetPhaseHomeo_eq_trans`, `packetMeasure`,
  `packetMeasure_transition`, `packetThresholdMeasure_transition`,
  `packetThresholdRadonMeasure_transition`, `packetDecoratedState_transition`
* `\label{thm:stationary-law}`, `\label{rem:transition-parameters}` —
  `ambientThresholdMeasure_ckVel_two_univ_pos`, `exists_compact_pos_ambientThresholdMeasure_ckVel`,
  `exists_stationary_markov_law_ckVel_packets`,
  `exists_stationary_markov_law_ckVel_oscillating_packets`
* `\label{thm:stationary-law}`, `\label{prop:time-atom}` (conditional endpoint alternative) —
  `conditional_endpoint_alternative_decoratedState`, `endpoint_four_way_alternative_decoratedState`

## Formalization Notes
None.
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2605_01873

open EuclideanSpace Function IncompressibleNavierStokes MeasureTheory Metric Set Filter
  TopologicalSpace
open scoped ContDiff CompactlySupported ENNReal Gradient Laplacian NNReal ProbabilityTheory
  RealInnerProductSpace Topology

/-! ### 1. Selected space-time packets and normalized field operations -/

/-- Selected space-time packet $Q = (x_0, t_0, r)$ consisting of a spatial center
$x_0 \in \mathbb{R}^3$, a base time $t_0 \in \mathbb{R}$, and a parabolic length scale
$r \in \mathbb{R}$. -/
@[ext]
structure ThresholdPacket where
  /-- Spatial center $x_0 \in \mathbb{R}^3$ of the packet. -/
  center : Vec3
  /-- Base time $t_0 \in \mathbb{R}$ of the packet. -/
  time : ℝ
  /-- Parabolic length scale $r \in \mathbb{R}$ of the packet. -/
  scale : ℝ

/-- Unit reference packet $Q = (0, 0, 1)$ centered at the space-time origin with unit scale. -/
def ThresholdPacket.unit : ThresholdPacket := ⟨0, 0, 1⟩
lemma ThresholdPacket.unit_def : ThresholdPacket.unit = ⟨0, 0, 1⟩ := rfl
@[simp, grind =] lemma ThresholdPacket.unit_center : ThresholdPacket.unit.center = 0 := rfl
@[simp, grind =] lemma ThresholdPacket.unit_time : ThresholdPacket.unit.time = 0 := rfl
@[simp, grind =] lemma ThresholdPacket.unit_scale : ThresholdPacket.unit.scale = 1 := rfl
lemma ThresholdPacket.scale_unit_pos : 0 < ThresholdPacket.unit.scale := zero_lt_one
instance instInhabitedThresholdPacket : Inhabited ThresholdPacket := ⟨ThresholdPacket.unit⟩

/-- Parabolic space-time coordinate map $(y, s) \mapsto (x_0 + r y, t_0 + r^2 s)$ associated to a
packet $Q = (x_0, t_0, r)$. -/
def packetCoord (Q : ThresholdPacket) (z : Spacetime3) : Spacetime3 :=
  (Q.center + Q.scale • z.1, Q.time + Q.scale ^ 2 * z.2)
lemma packetCoord_def (Q : ThresholdPacket) (z : Spacetime3) :
    packetCoord Q z = (Q.center + Q.scale • z.1, Q.time + Q.scale ^ 2 * z.2) := rfl
@[simp, grind =] lemma fst_packetCoord (Q : ThresholdPacket) (z : Spacetime3) :
    (packetCoord Q z).1 = Q.center + Q.scale • z.1 := rfl
@[simp, grind =] lemma snd_packetCoord (Q : ThresholdPacket) (z : Spacetime3) :
    (packetCoord Q z).2 = Q.time + Q.scale ^ 2 * z.2 := rfl
lemma packetCoord_eq_translateSpacetime (Q : ThresholdPacket) (z : Spacetime3) :
    packetCoord Q z = translateSpacetime (Q.center, Q.time) (parabolicPointScale Q.scale z) := by
  ext <;> simp [packetCoord_def, add_comm]

/-- Smoothness of `packetCoord Q` on $\mathbb{R}^3 \times \mathbb{R}$. -/
theorem contDiff_packetCoord {n : WithTop ℕ∞} (Q : ThresholdPacket) :
    ContDiff ℝ n (packetCoord Q) := by
  rw [show packetCoord Q = fun z : Spacetime3 ↦
      (Q.center + Q.scale • z.1, Q.time + Q.scale ^ 2 * z.2) from rfl]; fun_prop

/-- Continuity of `packetCoord Q` on $\mathbb{R}^3 \times \mathbb{R}$. -/
theorem continuous_packetCoord (Q : ThresholdPacket) : Continuous (packetCoord Q) :=
  (contDiff_packetCoord (n := ∞) Q).continuous

/-- Normalized packet velocity field $U_Q(y, s) = r u(x_0 + r y, t_0 + r^2 s)$ on
$\mathbb{R}^3 \times \mathbb{R}$. -/
def packetVel (Q : ThresholdPacket) (u : Spacetime3 → Vec3) (z : Spacetime3) : Vec3 :=
  Q.scale • u (Q.center + Q.scale • z.1, Q.time + Q.scale ^ 2 * z.2)
lemma packetVel_def (Q : ThresholdPacket) (u : Spacetime3 → Vec3) (z : Spacetime3) :
    packetVel Q u z = Q.scale • u (Q.center + Q.scale • z.1, Q.time + Q.scale ^ 2 * z.2) := rfl
@[simp, grind =] lemma packetVel_apply (Q : ThresholdPacket) (u : Spacetime3 → Vec3)
    (z : Spacetime3) :
    packetVel Q u z = Q.scale • u (Q.center + Q.scale • z.1, Q.time + Q.scale ^ 2 * z.2) := rfl
@[simp, grind =] lemma packetVel_coord_apply (Q : ThresholdPacket) (u : Spacetime3 → Vec3)
    (z : Spacetime3) (i : Fin 3) :
    packetVel Q u z i = Q.scale * u (Q.center + Q.scale • z.1, Q.time + Q.scale ^ 2 * z.2) i := rfl
lemma packetVel_unit (u : Spacetime3 → Vec3) : packetVel ThresholdPacket.unit u = u := by
  ext z i; simp

/-- Continuity of `packetVel Q u` for any continuous velocity field `u`. -/
theorem continuous_packetVel (Q : ThresholdPacket) {u : Spacetime3 → Vec3} (hu : Continuous u) :
    Continuous (packetVel Q u) := by
  rw [show packetVel Q u = fun z ↦ Q.scale • u (packetCoord Q z) from rfl]
  have hc := continuous_packetCoord Q; fun_prop

/-- $C^n$ regularity of `packetVel Q u` for any $C^n$ velocity field `u`. -/
theorem contDiff_packetVel {n : WithTop ℕ∞} (Q : ThresholdPacket) {u : Spacetime3 → Vec3}
    (hu : ContDiff ℝ n u) : ContDiff ℝ n (packetVel Q u) := by
  rw [show packetVel Q u = fun z ↦ Q.scale • u (packetCoord Q z) from rfl]
  have hc : ContDiff ℝ n (packetCoord Q) := contDiff_packetCoord Q; fun_prop

/-- Bundled continuous packet velocity field in $C(\mathbb{R}^3 \times \mathbb{R}, \mathbb{R}^3)$
for a continuous ambient velocity field $u$. -/
def packetVelCM (Q : ThresholdPacket) (u : Spacetime3 → Vec3) (hu : Continuous u) :
    C(Spacetime3, Vec3) := ⟨packetVel Q u, continuous_packetVel Q hu⟩
lemma packetVelCM_def (Q : ThresholdPacket) (u : Spacetime3 → Vec3) (hu : Continuous u) :
    packetVelCM Q u hu = ⟨packetVel Q u, continuous_packetVel Q hu⟩ := rfl
@[simp, grind =] lemma coe_packetVelCM (Q : ThresholdPacket) (u : Spacetime3 → Vec3)
    (hu : Continuous u) : (packetVelCM Q u hu : Spacetime3 → Vec3) = packetVel Q u := rfl
@[simp, grind =] lemma packetVelCM_apply (Q : ThresholdPacket) (u : Spacetime3 → Vec3)
    (hu : Continuous u) (z : Spacetime3) :
    packetVelCM Q u hu z = Q.scale • u (Q.center + Q.scale • z.1, Q.time + Q.scale ^ 2 * z.2) := rfl

/-- Normalized packet pressure field $P_Q(y, s) = r^2 p(x_0 + r y, t_0 + r^2 s)$ on
$\mathbb{R}^3 \times \mathbb{R}$. -/
def packetPress (Q : ThresholdPacket) (p : Spacetime3 → ℝ) (z : Spacetime3) : ℝ :=
  Q.scale ^ 2 * p (Q.center + Q.scale • z.1, Q.time + Q.scale ^ 2 * z.2)
lemma packetPress_def (Q : ThresholdPacket) (p : Spacetime3 → ℝ) (z : Spacetime3) :
    packetPress Q p z = Q.scale ^ 2 * p (Q.center + Q.scale • z.1, Q.time + Q.scale ^ 2 * z.2) :=
  rfl
@[simp, grind =] lemma packetPress_apply (Q : ThresholdPacket) (p : Spacetime3 → ℝ)
    (z : Spacetime3) :
    packetPress Q p z = Q.scale ^ 2 * p (Q.center + Q.scale • z.1, Q.time + Q.scale ^ 2 * z.2) :=
  rfl
lemma packetPress_unit (p : Spacetime3 → ℝ) : packetPress ThresholdPacket.unit p = p := by
  ext z; simp

/-- Continuity of `packetPress Q p` for any continuous scalar pressure field `p`. -/
theorem continuous_packetPress (Q : ThresholdPacket) {p : Spacetime3 → ℝ} (hp : Continuous p) :
    Continuous (packetPress Q p) := by
  rw [show packetPress Q p = fun z ↦ Q.scale ^ 2 * p (packetCoord Q z) from rfl]
  have hc := continuous_packetCoord Q; fun_prop

/-- $C^n$ regularity of `packetPress Q p` for any $C^n$ scalar pressure field `p`. -/
theorem contDiff_packetPress {n : WithTop ℕ∞} (Q : ThresholdPacket) {p : Spacetime3 → ℝ}
    (hp : ContDiff ℝ n p) : ContDiff ℝ n (packetPress Q p) := by
  rw [show packetPress Q p = fun z ↦ Q.scale ^ 2 * p (packetCoord Q z) from rfl]
  have hc : ContDiff ℝ n (packetCoord Q) := contDiff_packetCoord Q; fun_prop

/-- Bundled continuous packet pressure field in $C(\mathbb{R}^3 \times \mathbb{R}, \mathbb{R})$
for a continuous ambient pressure field $p$. -/
def packetPressCM (Q : ThresholdPacket) (p : Spacetime3 → ℝ) (hp : Continuous p) :
    C(Spacetime3, ℝ) := ⟨packetPress Q p, continuous_packetPress Q hp⟩
lemma packetPressCM_def (Q : ThresholdPacket) (p : Spacetime3 → ℝ) (hp : Continuous p) :
    packetPressCM Q p hp = ⟨packetPress Q p, continuous_packetPress Q hp⟩ := rfl
@[simp, grind =] lemma coe_packetPressCM (Q : ThresholdPacket) (p : Spacetime3 → ℝ)
    (hp : Continuous p) : (packetPressCM Q p hp : Spacetime3 → ℝ) = packetPress Q p := rfl
@[simp, grind =] lemma packetPressCM_apply (Q : ThresholdPacket) (p : Spacetime3 → ℝ)
    (hp : Continuous p) (z : Spacetime3) :
    packetPressCM Q p hp z =
      Q.scale ^ 2 * p (Q.center + Q.scale • z.1, Q.time + Q.scale ^ 2 * z.2) := rfl
lemma renormPressMap_eq_packetPressCM (Q : ThresholdPacket) (p : C(Spacetime3, ℝ)) :
    renormPressMap Q.scale (Q.center, Q.time) p = packetPressCM Q p p.continuous := by
  ext z; rw [renormPressMap_apply, packetPressCM_apply, ← packetCoord_eq_translateSpacetime]; rfl

/-- Normalized packet pressure class $[P_Q] \in \mathrm{PressureModTime}$ modulo functions of time,
obtained by applying `renormPressClass` at `(Q.scale, (Q.center, Q.time))` to `[p]`. -/
def packetPressClass (Q : ThresholdPacket) (p : C(Spacetime3, ℝ)) : PressureModTime :=
  renormPressClass Q.scale (Q.center, Q.time) (mkPressureClass p)
lemma packetPressClass_def (Q : ThresholdPacket) (p : C(Spacetime3, ℝ)) :
    packetPressClass Q p = renormPressClass Q.scale (Q.center, Q.time) (mkPressureClass p) := rfl

/-- `[P_Q]` coincides with the equivalence class of `packetPressCM Q p p.continuous`. -/
theorem packetPressClass_eq_mkPressureClass (Q : ThresholdPacket) (p : C(Spacetime3, ℝ)) :
    packetPressClass Q p = mkPressureClass (packetPressCM Q p p.continuous) := by
  rw [packetPressClass_def, renormPressClass_mkPressureClass, renormPressMap_eq_packetPressCM]
@[simp, grind =] lemma packetPressClass_unit (p : C(Spacetime3, ℝ)) :
    packetPressClass ThresholdPacket.unit p = mkPressureClass p := by
  rw [packetPressClass_eq_mkPressureClass]; congr 1; ext z; simp

/-- Normalized packet vorticity field $\Omega_Q(y, s) = r^2 \omega(x_0 + r y, t_0 + r^2 s)$ on
$\mathbb{R}^3 \times \mathbb{R}$. -/
def packetVorticity (Q : ThresholdPacket) (u : Spacetime3 → Vec3) (z : Spacetime3) : Vec3 :=
  Q.scale ^ 2 • vorticity u (Q.center + Q.scale • z.1, Q.time + Q.scale ^ 2 * z.2)
lemma packetVorticity_def (Q : ThresholdPacket) (u : Spacetime3 → Vec3) (z : Spacetime3) :
    packetVorticity Q u z =
      Q.scale ^ 2 • vorticity u (Q.center + Q.scale • z.1, Q.time + Q.scale ^ 2 * z.2) := rfl
@[simp, grind =] lemma packetVorticity_apply (Q : ThresholdPacket) (u : Spacetime3 → Vec3)
    (z : Spacetime3) :
    packetVorticity Q u z =
      Q.scale ^ 2 • vorticity u (Q.center + Q.scale • z.1, Q.time + Q.scale ^ 2 * z.2) := rfl
@[simp, grind =] lemma packetVorticity_coord_apply (Q : ThresholdPacket) (u : Spacetime3 → Vec3)
    (z : Spacetime3) (i : Fin 3) :
    packetVorticity Q u z i =
      Q.scale ^ 2 * vorticity u (Q.center + Q.scale • z.1, Q.time + Q.scale ^ 2 * z.2) i := rfl
lemma packetVorticity_unit (u : Spacetime3 → Vec3) :
    packetVorticity ThresholdPacket.unit u = vorticity u := by ext z i; simp

private lemma differentiableAt_packet_spatial_aff (Q : ThresholdPacket) (y : Vec3) :
    DifferentiableAt ℝ (fun y' : Vec3 ↦ Q.center + Q.scale • y') y := by
  fun_prop

private lemma fderiv_packet_spatial_slice (Q : ThresholdPacket) {g : Vec3 → ℝ}
    (hg : Differentiable ℝ g) (y : Vec3) (j : Fin 3) :
    fderiv ℝ (fun y' ↦ g (Q.center + Q.scale • y')) y (single j 1) =
      Q.scale * fderiv ℝ g (Q.center + Q.scale • y) (single j 1) := by
  have haff : HasFDerivAt (fun y' : Vec3 ↦ Q.center + Q.scale • y')
      (Q.scale • ContinuousLinearMap.id ℝ Vec3) y := by
    have h1 := (hasFDerivAt_const Q.center y).add
      ((Q.scale • ContinuousLinearMap.id ℝ Vec3).hasFDerivAt (x := y))
    rw [zero_add] at h1
    exact h1
  have hcomp := (hg (Q.center + Q.scale • y)).hasFDerivAt.comp y haff
  change fderiv ℝ (g ∘ fun y' : Vec3 ↦ Q.center + Q.scale • y') y (single j 1) = _
  rw [hcomp.fderiv]
  simp [smul_eq_mul]

/-- The spatial curl `vorticity (packetVel Q u)` of the normalized packet velocity field $U_Q$
coincides pointwise with `packetVorticity Q u` ($\Omega_Q$) for every $C^1$ velocity field $u$. -/
theorem vorticity_packetVel_eq (Q : ThresholdPacket) {u : Spacetime3 → Vec3}
    (hu : ContDiff ℝ 1 u) (z : Spacetime3) :
    vorticity (packetVel Q u) z = packetVorticity Q u z := by
  let t' : ℝ := Q.time + Q.scale ^ 2 * z.2
  have hslice_diff : ∀ k : Fin 3, Differentiable ℝ (fun x : Vec3 ↦ u (x, t') k) := fun k ↦
    (((proj k : Vec3 →L[ℝ] ℝ).contDiff.comp (hu.comp (contDiff_id.prodMk contDiff_const)))
      |>.differentiable one_ne_zero)
  have hderiv : ∀ k j : Fin 3,
      fderiv ℝ (fun y' ↦ packetVel Q u (y', z.2) k) z.1 (single j 1) =
        Q.scale ^ 2 *
          fderiv ℝ (fun x : Vec3 ↦ u (x, t') k) (Q.center + Q.scale • z.1) (single j 1) :=
    fun k j ↦ by
      have h1 : DifferentiableAt ℝ (fun y' : Vec3 ↦ u (Q.center + Q.scale • y', t') k) z.1 :=
        (hslice_diff k _).comp z.1 (differentiableAt_packet_spatial_aff Q z.1)
      change fderiv ℝ (fun y' : Vec3 ↦ Q.scale * u (Q.center + Q.scale • y', t') k) z.1
        (single j 1) = _
      rw [fderiv_const_mul h1, smul_apply, smul_eq_mul,
        fderiv_packet_spatial_slice Q (hslice_diff k) z.1 j]
      ring
  ext m
  rw [vorticity_apply, vecCurl_apply, packetVorticity_coord_apply, vorticity_apply, vecCurl_apply,
    hderiv (curlIndexPair m).2 (curlIndexPair m).1,
    hderiv (curlIndexPair m).1 (curlIndexPair m).2]
  dsimp only [t']; ring

/-- Scalar vorticity magnitude of `packetVel Q u` scales by $r^2$:
`vorticityMag (packetVel Q u) z = Q.scale ^ 2 * vorticityMag u (packetCoord Q z)`. -/
theorem vorticityMag_packetVel_eq (Q : ThresholdPacket) {u : Spacetime3 → Vec3}
    (hu : ContDiff ℝ 1 u) (z : Spacetime3) :
    vorticityMag (packetVel Q u) z =
      Q.scale ^ 2 * vorticityMag u (Q.center + Q.scale • z.1, Q.time + Q.scale ^ 2 * z.2) := by
  rw [vorticityMag_def, vorticity_packetVel_eq Q hu z, packetVorticity_def, norm_smul,
    Real.norm_of_nonneg (sq_nonneg Q.scale), ← vorticityMag_def]

/-- Parabolic Navier–Stokes scaling invariance on packets: if `(u, p)` is a smooth incompressible
Navier–Stokes solution with viscosity `ν` on `[t₀, t₁]` and `0 < Q.scale`, then
`(packetVel Q u, packetPress Q p)` is a smooth incompressible Navier–Stokes solution with the same
viscosity `ν` on `[(t₀ - Q.time) / Q.scale ^ 2, (t₁ - Q.time) / Q.scale ^ 2]`. -/
theorem isSmoothNavierStokesOn_packetVel {ν t₀ t₁ : ℝ} {u : Spacetime3 → Vec3}
    {p : Spacetime3 → ℝ} (hns : IsSmoothNavierStokesOn ν t₀ t₁ u p) (Q : ThresholdPacket)
    (hr : 0 < Q.scale) :
    IsSmoothNavierStokesOn ν ((t₀ - Q.time) / Q.scale ^ 2) ((t₁ - Q.time) / Q.scale ^ 2)
      (packetVel Q u) (packetPress Q p) := by
  obtain ⟨hu, hp, hdiv, hmom⟩ := isSmoothNavierStokesOn_iff.mp hns
  have hr2_pos : 0 < Q.scale ^ 2 := sq_pos_of_pos hr
  rw [isSmoothNavierStokesOn_iff]
  refine ⟨contDiff_packetVel Q hu, contDiff_packetPress Q hp, ?_, ?_⟩
  · intro z hz
    have hzt : (packetCoord Q z).2 ∈ Icc t₀ t₁ := by
      rcases hz with ⟨hz1, hz2⟩
      rw [div_le_iff₀ hr2_pos] at hz1; rw [le_div_iff₀ hr2_pos] at hz2
      exact ⟨by simp only [snd_packetCoord]; linarith, by simp only [snd_packetCoord]; linarith⟩
    have hslice : ∀ i : Fin 3, Differentiable ℝ (fun x ↦ u (x, (packetCoord Q z).2) i) := fun i ↦
      (((proj i : Vec3 →L[ℝ] ℝ).contDiff.comp (hu.comp (contDiff_id.prodMk contDiff_const)))
        |>.differentiable (by simp))
    have hterm : ∀ i : Fin 3, fderiv ℝ (fun y ↦ packetVel Q u (y, z.2) i) z.1 (single i 1) =
        Q.scale ^ 2 * fderiv ℝ (fun x ↦ u (x, (packetCoord Q z).2) i) (packetCoord Q z).1
          (single i 1) := fun i ↦ by
      have hd : DifferentiableAt ℝ
          (fun y : Vec3 ↦ u (Q.center + Q.scale • y, (packetCoord Q z).2) i) z.1 :=
        (hslice i _).comp z.1 (differentiableAt_packet_spatial_aff Q z.1)
      change fderiv ℝ (fun y : Vec3 ↦ Q.scale * u (Q.center + Q.scale • y,
        (packetCoord Q z).2) i) z.1 (single i 1) = _
      rw [fderiv_const_mul hd, smul_apply, smul_eq_mul,
        fderiv_packet_spatial_slice Q (hslice i) z.1 i, fst_packetCoord]
      ring
    rw [spatialDiv_apply]; simp_rw [hterm, ← Finset.mul_sum, ← spatialDiv_apply]
    rw [hdiv (packetCoord Q z) hzt, mul_zero]
  · intro z hz
    let z' : Spacetime3 := packetCoord Q z
    have hzt : z'.2 ∈ Icc t₀ t₁ := by
      rcases hz with ⟨hz1, hz2⟩
      rw [div_le_iff₀ hr2_pos] at hz1; rw [le_div_iff₀ hr2_pos] at hz2
      exact ⟨by dsimp [z']; linarith, by dsimp [z']; linarith⟩
    have htd : timeDerivSpacetime (packetVel Q u) z = Q.scale ^ 3 • timeDerivSpacetime u z' := by
      have ht_aff : HasDerivAt (fun s : ℝ ↦ (z'.1, Q.time + Q.scale ^ 2 * s))
          ((0 : Vec3), Q.scale ^ 2) z.2 := by
        have hs : HasDerivAt (fun s : ℝ ↦ Q.time + Q.scale ^ 2 * s) (Q.scale ^ 2) z.2 := by
          have h1 := (hasDerivAt_const z.2 Q.time).add
            ((hasDerivAt_id z.2).const_mul (Q.scale ^ 2))
          rwa [zero_add, mul_one] at h1
        exact (hasDerivAt_const z.2 z'.1).prodMk hs
      have hu_t : HasDerivAt (fun τ : ℝ ↦ u (z'.1, τ)) (fderiv ℝ u z' (0, 1)) z'.2 :=
        ((hu.differentiable (by simp) z').hasFDerivAt).comp_hasDerivAt z'.2
          ((hasDerivAt_const z'.2 z'.1).prodMk (hasDerivAt_id z'.2))
      have hu_s : HasDerivAt (fun s : ℝ ↦ packetVel Q u (z.1, s))
          (Q.scale • (fderiv ℝ u z' (0, Q.scale ^ 2))) z.2 :=
        (((hu.differentiable (by simp) z').hasFDerivAt).comp_hasDerivAt z.2 ht_aff).const_smul
          Q.scale
      have hlin : ((0 : Vec3), Q.scale ^ 2) = Q.scale ^ 2 • ((0 : Vec3), (1 : ℝ)) := by
        ext i <;> simp
      rw [timeDerivSpacetime_apply, timeDerivSpacetime_apply, hu_s.deriv, hu_t.deriv, hlin,
        map_smul, smul_smul]; ring_nf
    have hslice_u : ∀ i : Fin 3, ContDiff ℝ ∞ (fun x : Vec3 ↦ u (x, z'.2) i) := fun i ↦
      (proj i : Vec3 →L[ℝ] ℝ).contDiff.comp (hu.comp (contDiff_id.prodMk contDiff_const))
    have hgrad_u : ∀ (i : Fin 3) (w : Vec3), ∇ (fun y ↦ packetVel Q u (y, z.2) i) w =
        Q.scale ^ 2 • ∇ (fun x ↦ u (x, z'.2) i) (Q.center + Q.scale • w) := fun i w ↦ by
      ext j
      rw [gradient_apply_eq_fderiv, PiLp.smul_apply, smul_eq_mul, gradient_apply_eq_fderiv]
      have hd : DifferentiableAt ℝ (fun y : Vec3 ↦ u (Q.center + Q.scale • y, z'.2) i) w :=
        (((hslice_u i).differentiable (by simp)) _).comp w (differentiableAt_packet_spatial_aff Q w)
      change fderiv ℝ (fun y : Vec3 ↦ Q.scale * u (Q.center + Q.scale • y, z'.2) i) w
        (single j 1) = _
      rw [fderiv_const_mul hd, smul_apply, smul_eq_mul,
        fderiv_packet_spatial_slice Q ((hslice_u i).differentiable (by simp)) w j]
      ring
    have hconv : spatialConvection (fun y ↦ packetVel Q u (y, z.2))
          (fun y ↦ packetVel Q u (y, z.2)) z.1 =
        Q.scale ^ 3 • spatialConvection (fun x ↦ u (x, z'.2)) (fun x ↦ u (x, z'.2)) z'.1 := by
      ext i
      rw [spatialConvection_apply, PiLp.smul_apply, spatialConvection_apply, hgrad_u i z.1,
        inner_smul_right, packetVel_apply, inner_smul_left, RCLike.conj_to_real, smul_eq_mul]
      dsimp only [z', packetCoord]; ring
    have hgrad_p : ∇ (fun y ↦ packetPress Q p (y, z.2)) z.1 =
        Q.scale ^ 3 • ∇ (fun x ↦ p (x, z'.2)) z'.1 := by
      have hp_slice : Differentiable ℝ (fun x : Vec3 ↦ p (x, z'.2)) :=
        (hp.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp)
      ext j
      rw [gradient_apply_eq_fderiv, PiLp.smul_apply, smul_eq_mul, gradient_apply_eq_fderiv]
      have hd : DifferentiableAt ℝ (fun y : Vec3 ↦ p (Q.center + Q.scale • y, z'.2)) z.1 :=
        (hp_slice _).comp z.1 (differentiableAt_packet_spatial_aff Q z.1)
      change fderiv ℝ (fun y : Vec3 ↦ Q.scale ^ 2 * p (Q.center + Q.scale • y, z'.2)) z.1
        (single j 1) = _
      rw [fderiv_const_mul hd, smul_apply, smul_eq_mul,
        fderiv_packet_spatial_slice Q hp_slice z.1 j]
      dsimp only [z']; rw [fst_packetCoord]; ring
    have hlap : vecLaplacian (fun y ↦ packetVel Q u (y, z.2)) z.1 =
        Q.scale ^ 3 • vecLaplacian (fun x ↦ u (x, z'.2)) z'.1 := by
      let b := basisFun (Fin 3) ℝ
      have hb : ∀ j : Fin 3, b j = single j (1 : ℝ) := fun j ↦ by simp [b]
      ext i
      rw [vecLaplacian_apply, PiLp.smul_apply, vecLaplacian_apply, smul_eq_mul]
      have hf1 : DifferentiableAt ℝ (fderiv ℝ (fun y ↦ packetVel Q u (y, z.2) i)) z.1 :=
        ((((proj i : Vec3 →L[ℝ] ℝ).contDiff.comp ((contDiff_packetVel Q hu).comp
          (contDiff_id.prodMk contDiff_const))).fderiv_right (m := 1) (by simp)).differentiable
          one_ne_zero) z.1
      have hf2 : DifferentiableAt ℝ (fderiv ℝ (fun x ↦ u (x, z'.2) i)) z'.1 :=
        (((hslice_u i).fderiv_right (m := 1) (by simp)).differentiable one_ne_zero) z'.1
      rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b hf1,
        TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b hf2, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hb j]
      have h1 : (fun w ↦ fderiv ℝ (fun y ↦ packetVel Q u (y, z.2) i) w (single j 1)) =
          fun w ↦ Q.scale ^ 2 *
            fderiv ℝ (fun x ↦ u (x, z'.2) i) (Q.center + Q.scale • w) (single j 1) :=
        funext fun w ↦ by
          simpa [gradient_apply_eq_fderiv] using congr_arg (fun v : Vec3 ↦ v j) (hgrad_u i w)
      have hd_inner : Differentiable ℝ
          (fun x : Vec3 ↦ fderiv ℝ (fun p ↦ u (p, z'.2) i) x (single j 1)) :=
        (((hslice_u i).fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).differentiable
          (by simp)
      have hd_comp : DifferentiableAt ℝ (fun w : Vec3 ↦
          fderiv ℝ (fun p ↦ u (p, z'.2) i) (Q.center + Q.scale • w) (single j 1)) z.1 :=
        (hd_inner _).comp z.1 (differentiableAt_packet_spatial_aff Q z.1)
      rw [h1, fderiv_const_mul hd_comp, smul_apply, smul_eq_mul,
        fderiv_packet_spatial_slice Q hd_inner z.1 j]
      dsimp only [z']; rw [fst_packetCoord]; ring
    rw [htd, hconv, hgrad_p, hlap]
    have hmom_z := congr_arg (fun v : Vec3 ↦ Q.scale ^ 3 • v) (hmom z' hzt)
    simpa [smul_add, smul_smul, mul_comm] using hmom_z

/-! ### 2. Inter-packet transition parameters and exact field covariance -/

/-- Relative scale ratio $\lambda = r_2 / r_1$ from packet $Q_1$ to packet $Q_2$. -/
def transitionScale (Q₁ Q₂ : ThresholdPacket) : ℝ := Q₂.scale / Q₁.scale
lemma transitionScale_def (Q₁ Q₂ : ThresholdPacket) :
    transitionScale Q₁ Q₂ = Q₂.scale / Q₁.scale := rfl
@[simp, grind =] lemma transitionScale_apply (Q₁ Q₂ : ThresholdPacket) :
    transitionScale Q₁ Q₂ = Q₂.scale / Q₁.scale := rfl
lemma transitionScale_pos {Q₁ Q₂ : ThresholdPacket} (hr₁ : 0 < Q₁.scale) (hr₂ : 0 < Q₂.scale) :
    0 < transitionScale Q₁ Q₂ := div_pos hr₂ hr₁
lemma transitionScale_self {Q : ThresholdPacket} (hQ : Q.scale ≠ 0) : transitionScale Q Q = 1 :=
  div_self hQ
lemma transitionScale_trans (Q₁ Q₂ Q₃ : ThresholdPacket) (hQ₂ : Q₂.scale ≠ 0) :
    transitionScale Q₁ Q₃ = transitionScale Q₁ Q₂ * transitionScale Q₂ Q₃ := by
  simp only [transitionScale_apply]; field_simp [hQ₂]

/-- Relative spatial center shift $a = r_1^{-1}(x_2 - x_1)$ from packet $Q_1$ to packet $Q_2$. -/
def transitionShift (Q₁ Q₂ : ThresholdPacket) : Vec3 := Q₁.scale⁻¹ • (Q₂.center - Q₁.center)
lemma transitionShift_def (Q₁ Q₂ : ThresholdPacket) :
    transitionShift Q₁ Q₂ = Q₁.scale⁻¹ • (Q₂.center - Q₁.center) := rfl
@[simp, grind =] lemma transitionShift_apply (Q₁ Q₂ : ThresholdPacket) :
    transitionShift Q₁ Q₂ = Q₁.scale⁻¹ • (Q₂.center - Q₁.center) := rfl
lemma transitionShift_self (Q : ThresholdPacket) : transitionShift Q Q = 0 := by simp
lemma transitionShift_trans {Q₁ Q₂ Q₃ : ThresholdPacket} (hQ₂ : Q₂.scale ≠ 0) :
    transitionShift Q₁ Q₃ =
      transitionShift Q₁ Q₂ + transitionScale Q₁ Q₂ • transitionShift Q₂ Q₃ := by
  ext i; simp only [transitionShift_apply, transitionScale_apply, PiLp.add_apply, PiLp.smul_apply,
    PiLp.sub_apply, smul_eq_mul]; field_simp [hQ₂]; ring

/-- Relative parabolic time shift $b = r_1^{-2}(t_2 - t_1)$ from packet $Q_1$ to packet $Q_2$. -/
def transitionTimeShift (Q₁ Q₂ : ThresholdPacket) : ℝ := (Q₁.scale ^ 2)⁻¹ * (Q₂.time - Q₁.time)
lemma transitionTimeShift_def (Q₁ Q₂ : ThresholdPacket) :
    transitionTimeShift Q₁ Q₂ = (Q₁.scale ^ 2)⁻¹ * (Q₂.time - Q₁.time) := rfl
@[simp, grind =] lemma transitionTimeShift_apply (Q₁ Q₂ : ThresholdPacket) :
    transitionTimeShift Q₁ Q₂ = (Q₁.scale ^ 2)⁻¹ * (Q₂.time - Q₁.time) := rfl
lemma transitionTimeShift_self (Q : ThresholdPacket) : transitionTimeShift Q Q = 0 := by simp
lemma transitionTimeShift_trans {Q₁ Q₂ Q₃ : ThresholdPacket} (hQ₂ : Q₂.scale ≠ 0) :
    transitionTimeShift Q₁ Q₃ =
      transitionTimeShift Q₁ Q₂ + transitionScale Q₁ Q₂ ^ 2 * transitionTimeShift Q₂ Q₃ := by
  simp only [transitionTimeShift_apply, transitionScale_apply]; field_simp [hQ₂]; ring

private lemma packetCoord_transition_eq {Q₁ Q₂ : ThresholdPacket} (hQ₁ : Q₁.scale ≠ 0)
    (Y : Vec3) (S : ℝ) :
    (Q₁.center + Q₁.scale • (transitionShift Q₁ Q₂ + transitionScale Q₁ Q₂ • Y),
      Q₁.time + Q₁.scale ^ 2 * (transitionTimeShift Q₁ Q₂ + transitionScale Q₁ Q₂ ^ 2 * S)) =
      (Q₂.center + Q₂.scale • Y, Q₂.time + Q₂.scale ^ 2 * S) := by
  have hr2 : Q₁.scale ^ 2 ≠ 0 := pow_ne_zero 2 hQ₁
  ext i
  · simp only [transitionShift_apply, transitionScale_apply, PiLp.add_apply, PiLp.smul_apply,
      PiLp.sub_apply, smul_eq_mul]
    field_simp [hQ₁]; ring
  · simp only [transitionTimeShift_apply, transitionScale_apply]
    field_simp [hQ₁, hr2]; ring

/-- Exact velocity transition identity $U_2(Y, S) = \lambda U_1(a + \lambda Y, b + \lambda^2 S)$
between normalized velocities of packets $Q_1$ and $Q_2$ when $Q_1.\mathrm{scale} \ne 0$. -/
theorem packetVel_transition {Q₁ Q₂ : ThresholdPacket} (hQ₁ : Q₁.scale ≠ 0)
    (u : Spacetime3 → Vec3) (Y : Vec3) (S : ℝ) :
    packetVel Q₂ u (Y, S) =
      transitionScale Q₁ Q₂ • packetVel Q₁ u
        (transitionShift Q₁ Q₂ + transitionScale Q₁ Q₂ • Y,
          transitionTimeShift Q₁ Q₂ + transitionScale Q₁ Q₂ ^ 2 * S) := by
  rw [packetVel_apply, packetVel_apply, packetCoord_transition_eq hQ₁ Y S, smul_smul,
    transitionScale_apply, div_mul_cancel₀ _ hQ₁]

/-- Bundled continuous-map form of `packetVel_transition`. -/
theorem packetVelCM_transition {Q₁ Q₂ : ThresholdPacket} (hQ₁ : Q₁.scale ≠ 0)
    {u : Spacetime3 → Vec3} (hu : Continuous u) (Y : Vec3) (S : ℝ) :
    packetVelCM Q₂ u hu (Y, S) =
      transitionScale Q₁ Q₂ • packetVelCM Q₁ u hu
        (transitionShift Q₁ Q₂ + transitionScale Q₁ Q₂ • Y,
          transitionTimeShift Q₁ Q₂ + transitionScale Q₁ Q₂ ^ 2 * S) :=
  packetVel_transition hQ₁ u Y S

/-- Exact pressure transition identity $P_2(Y, S) = \lambda^2 P_1(a + \lambda Y, b + \lambda^2 S)$
between normalized pressures of packets $Q_1$ and $Q_2$ when $Q_1.\mathrm{scale} \ne 0$. -/
theorem packetPress_transition {Q₁ Q₂ : ThresholdPacket} (hQ₁ : Q₁.scale ≠ 0)
    (p : Spacetime3 → ℝ) (Y : Vec3) (S : ℝ) :
    packetPress Q₂ p (Y, S) =
      transitionScale Q₁ Q₂ ^ 2 * packetPress Q₁ p
        (transitionShift Q₁ Q₂ + transitionScale Q₁ Q₂ • Y,
          transitionTimeShift Q₁ Q₂ + transitionScale Q₁ Q₂ ^ 2 * S) := by
  rw [packetPress_apply, packetPress_apply, packetCoord_transition_eq hQ₁ Y S, ← mul_assoc,
    transitionScale_apply, div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 hQ₁)]

/-- Exact pressure-class transition identity $[P_2] = \mathcal{R}_{\lambda, (a, b)}([P_1])$ in
`PressureModTime` modulo functions of time when $Q_1.\mathrm{scale} \ne 0$. -/
theorem packetPressClass_transition {Q₁ Q₂ : ThresholdPacket} (hQ₁ : Q₁.scale ≠ 0)
    (p : C(Spacetime3, ℝ)) :
    packetPressClass Q₂ p =
      renormPressClass (transitionScale Q₁ Q₂)
        (transitionShift Q₁ Q₂, transitionTimeShift Q₁ Q₂) (packetPressClass Q₁ p) := by
  rw [packetPressClass_def, packetPressClass_def, renormPressClass_renormPressClass]
  have hmul : Q₁.scale * transitionScale Q₁ Q₂ = Q₂.scale := by
    rw [transitionScale_apply, mul_div_cancel₀ _ hQ₁]
  have hcenter : translateSpacetime (Q₁.center, Q₁.time)
      (parabolicPointScale Q₁.scale (transitionShift Q₁ Q₂, transitionTimeShift Q₁ Q₂)) =
      (Q₂.center, Q₂.time) := by
    have hr2 : Q₁.scale ^ 2 ≠ 0 := pow_ne_zero 2 hQ₁
    ext i
    · simp only [fst_translateSpacetime, fst_parabolicPointScale, transitionShift_apply,
        PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      field_simp [hQ₁]; ring
    · simp only [snd_translateSpacetime, snd_parabolicPointScale, transitionTimeShift_apply]
      field_simp [hr2]; ring
  rw [hmul, hcenter]

/-- Exact vorticity transition identity
$\Omega_2(Y, S) = \lambda^2 \Omega_1(a + \lambda Y, b + \lambda^2 S)$ between normalized
vorticities of packets $Q_1$ and $Q_2$ when $Q_1.\mathrm{scale} \ne 0$. -/
theorem packetVorticity_transition {Q₁ Q₂ : ThresholdPacket} (hQ₁ : Q₁.scale ≠ 0)
    (u : Spacetime3 → Vec3) (Y : Vec3) (S : ℝ) :
    packetVorticity Q₂ u (Y, S) =
      transitionScale Q₁ Q₂ ^ 2 • packetVorticity Q₁ u
        (transitionShift Q₁ Q₂ + transitionScale Q₁ Q₂ • Y,
          transitionTimeShift Q₁ Q₂ + transitionScale Q₁ Q₂ ^ 2 * S) := by
  rw [packetVorticity_apply, packetVorticity_apply, packetCoord_transition_eq hQ₁ Y S, smul_smul,
    transitionScale_apply, div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 hQ₁)]

/-- Transition identity directly for `vorticity (packetVel Q u)` when $u$ is $C^1$ and
$Q_1.\mathrm{scale} \ne 0$. -/
theorem vorticity_packetVel_transition {Q₁ Q₂ : ThresholdPacket} (hQ₁ : Q₁.scale ≠ 0)
    {u : Spacetime3 → Vec3} (hu : ContDiff ℝ 1 u) (Y : Vec3) (S : ℝ) :
    vorticity (packetVel Q₂ u) (Y, S) =
      transitionScale Q₁ Q₂ ^ 2 • vorticity (packetVel Q₁ u)
        (transitionShift Q₁ Q₂ + transitionScale Q₁ Q₂ • Y,
          transitionTimeShift Q₁ Q₂ + transitionScale Q₁ Q₂ ^ 2 * S) := by
  rw [vorticity_packetVel_eq Q₂ hu, vorticity_packetVel_eq Q₁ hu,
    packetVorticity_transition hQ₁ u Y S]

/-! ### 3. Phase-space coordinate homeomorphisms and threshold-measure covariance -/

/-- Inter-packet threshold phase-space homeomorphism
$\mathcal{A}_{\lambda, a, b}(y, s, \beta) =
(\lambda^{-1}(y - a), \lambda^{-2}(s - b), \lambda^2 \beta)$
on `ThresholdPhaseSpace = Vec3 × ℝ × Set.Ioi (0 : ℝ)` for $\lambda > 0$. -/
def transitionPhaseHomeo (lam : ℝ) (hlam : 0 < lam) (a : Vec3) (b : ℝ) :
    ThresholdPhaseSpace ≃ₜ ThresholdPhaseSpace where
  toFun q := (lam⁻¹ • (q.1 - a), (lam ^ 2)⁻¹ * (q.2.1 - b),
    ⟨lam ^ 2 * (q.2.2 : ℝ), mul_pos (sq_pos_of_pos hlam) q.2.2.2⟩)
  invFun w := (a + lam • w.1, b + lam ^ 2 * w.2.1,
    ⟨(lam ^ 2)⁻¹ * (w.2.2 : ℝ), mul_pos (inv_pos.mpr (sq_pos_of_pos hlam)) w.2.2.2⟩)
  left_inv q := by
    have h1 : lam ≠ 0 := hlam.ne'; have h2 : lam ^ 2 ≠ 0 := pow_ne_zero 2 h1
    rcases q with ⟨y, s, ⟨β, hβ⟩⟩
    refine Prod.ext ?_ (Prod.ext (by dsimp only; field_simp [h2]; ring)
      (Subtype.ext (by dsimp only; field_simp [h2])))
    ext i; simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    field_simp [h1]; ring
  right_inv w := by
    have h1 : lam ≠ 0 := hlam.ne'; have h2 : lam ^ 2 ≠ 0 := pow_ne_zero 2 h1
    rcases w with ⟨y, s, ⟨β, hβ⟩⟩
    refine Prod.ext ?_ (Prod.ext (by dsimp only; field_simp [h2]; ring)
      (Subtype.ext (by dsimp only; field_simp [h2])))
    ext i; simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    field_simp [h1]; ring
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

lemma transitionPhaseHomeo_def (lam : ℝ) (hlam : 0 < lam) (a : Vec3) (b : ℝ)
    (q : ThresholdPhaseSpace) : transitionPhaseHomeo lam hlam a b q =
      (lam⁻¹ • (q.1 - a), (lam ^ 2)⁻¹ * (q.2.1 - b),
        ⟨lam ^ 2 * (q.2.2 : ℝ), mul_pos (sq_pos_of_pos hlam) q.2.2.2⟩) := rfl
@[simp, grind =] lemma transitionPhaseHomeo_apply (lam : ℝ) (hlam : 0 < lam) (a : Vec3) (b : ℝ)
    (q : ThresholdPhaseSpace) : transitionPhaseHomeo lam hlam a b q =
      (lam⁻¹ • (q.1 - a), (lam ^ 2)⁻¹ * (q.2.1 - b),
        ⟨lam ^ 2 * (q.2.2 : ℝ), mul_pos (sq_pos_of_pos hlam) q.2.2.2⟩) := rfl
@[simp, grind =] lemma transitionPhaseHomeo_symm_apply (lam : ℝ) (hlam : 0 < lam) (a : Vec3)
    (b : ℝ) (w : ThresholdPhaseSpace) : (transitionPhaseHomeo lam hlam a b).symm w =
      (a + lam • w.1, b + lam ^ 2 * w.2.1,
        ⟨(lam ^ 2)⁻¹ * (w.2.2 : ℝ), mul_pos (inv_pos.mpr (sq_pos_of_pos hlam)) w.2.2.2⟩) := rfl
lemma transitionPhaseHomeo_one :
    transitionPhaseHomeo 1 zero_lt_one 0 0 = Homeomorph.refl ThresholdPhaseSpace := by
  ext ⟨y, s, ⟨β, hβ⟩⟩ : 1
  refine Prod.ext (by simp) (Prod.ext (by simp) (Subtype.ext (by simp)))

/-- Packet threshold phase-space coordinate homeomorphism
$\Phi_Q(x, t, a) = (r^{-1}(x - x_0), r^{-2}(t - t_0), r^2 a)$ on `ThresholdPhaseSpace` for
$Q = (x_0, t_0, r)$ with $r > 0$. -/
def packetPhaseHomeo (Q : ThresholdPacket) (hr : 0 < Q.scale) :
    ThresholdPhaseSpace ≃ₜ ThresholdPhaseSpace where
  toFun xta := (Q.scale⁻¹ • (xta.1 - Q.center), (Q.scale ^ 2)⁻¹ * (xta.2.1 - Q.time),
    ⟨Q.scale ^ 2 * (xta.2.2 : ℝ), mul_pos (sq_pos_of_pos hr) xta.2.2.2⟩)
  invFun ysb := (Q.center + Q.scale • ysb.1, Q.time + Q.scale ^ 2 * ysb.2.1,
    ⟨(Q.scale ^ 2)⁻¹ * (ysb.2.2 : ℝ), mul_pos (inv_pos.mpr (sq_pos_of_pos hr)) ysb.2.2.2⟩)
  left_inv := (transitionPhaseHomeo Q.scale hr Q.center Q.time).left_inv
  right_inv := (transitionPhaseHomeo Q.scale hr Q.center Q.time).right_inv
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

lemma packetPhaseHomeo_def (Q : ThresholdPacket) (hr : 0 < Q.scale) (xta : ThresholdPhaseSpace) :
    packetPhaseHomeo Q hr xta =
      (Q.scale⁻¹ • (xta.1 - Q.center), (Q.scale ^ 2)⁻¹ * (xta.2.1 - Q.time),
        ⟨Q.scale ^ 2 * (xta.2.2 : ℝ), mul_pos (sq_pos_of_pos hr) xta.2.2.2⟩) := rfl
@[simp, grind =] lemma packetPhaseHomeo_apply (Q : ThresholdPacket) (hr : 0 < Q.scale)
    (xta : ThresholdPhaseSpace) : packetPhaseHomeo Q hr xta =
      (Q.scale⁻¹ • (xta.1 - Q.center), (Q.scale ^ 2)⁻¹ * (xta.2.1 - Q.time),
        ⟨Q.scale ^ 2 * (xta.2.2 : ℝ), mul_pos (sq_pos_of_pos hr) xta.2.2.2⟩) := rfl
@[simp, grind =] lemma packetPhaseHomeo_symm_apply (Q : ThresholdPacket) (hr : 0 < Q.scale)
    (ysb : ThresholdPhaseSpace) : (packetPhaseHomeo Q hr).symm ysb =
      (Q.center + Q.scale • ysb.1, Q.time + Q.scale ^ 2 * ysb.2.1,
        ⟨(Q.scale ^ 2)⁻¹ * (ysb.2.2 : ℝ), mul_pos (inv_pos.mpr (sq_pos_of_pos hr)) ysb.2.2.2⟩) :=
  rfl

/-- Exact phase-space coordinate composition law
$\Phi_2(x, t, a) = \mathcal{A}_{1,2}(\Phi_1(x, t, a))$ for positive-scale packets $Q_1, Q_2$. -/
theorem packetPhaseHomeo_eq_trans {Q₁ Q₂ : ThresholdPacket} (hr₁ : 0 < Q₁.scale)
    (hr₂ : 0 < Q₂.scale) (xta : ThresholdPhaseSpace) :
    packetPhaseHomeo Q₂ hr₂ xta =
      transitionPhaseHomeo (transitionScale Q₁ Q₂) (div_pos hr₂ hr₁)
        (transitionShift Q₁ Q₂) (transitionTimeShift Q₁ Q₂) (packetPhaseHomeo Q₁ hr₁ xta) := by
  have h1 : Q₁.scale ≠ 0 := hr₁.ne'; have h2 : Q₂.scale ≠ 0 := hr₂.ne'
  rcases xta with ⟨x, t, ⟨a, ha⟩⟩
  refine Prod.ext ?_ (Prod.ext ?_ (Subtype.ext ?_))
  · ext i; simp only [packetPhaseHomeo_apply, transitionPhaseHomeo_apply, transitionScale_apply,
      transitionShift_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    field_simp [h1, h2]; ring
  · simp only [packetPhaseHomeo_apply, transitionPhaseHomeo_apply, transitionScale_apply,
      transitionTimeShift_apply]; field_simp [h1, h2]; ring
  · simp only [packetPhaseHomeo_apply, transitionPhaseHomeo_apply, transitionScale_apply]
    field_simp [h1]

/-- Bundled homeomorphism composition form of `packetPhaseHomeo_eq_trans`. -/
theorem packetPhaseHomeo_eq_homeomorph_trans {Q₁ Q₂ : ThresholdPacket} (hr₁ : 0 < Q₁.scale)
    (hr₂ : 0 < Q₂.scale) :
    packetPhaseHomeo Q₂ hr₂ = (packetPhaseHomeo Q₁ hr₁).trans
      (transitionPhaseHomeo (transitionScale Q₁ Q₂) (div_pos hr₂ hr₁)
        (transitionShift Q₁ Q₂) (transitionTimeShift Q₁ Q₂)) := by
  ext xta : 1; exact packetPhaseHomeo_eq_trans hr₁ hr₂ xta

/-- Normalized packet measure $\mu_Q = r^{2p-3} (\Phi_Q)_\# m$ on `ThresholdPhaseSpace` for a
positive-scale packet $Q$ and exponent $p \in \mathbb{R}$. -/
def packetMeasure (Q : ThresholdPacket) (hr : 0 < Q.scale) (p : ℝ)
    (m : Measure ThresholdPhaseSpace) : Measure ThresholdPhaseSpace :=
  ENNReal.ofReal (Q.scale ^ (2 * p - 3)) • Measure.map (packetPhaseHomeo Q hr) m
lemma packetMeasure_def (Q : ThresholdPacket) (hr : 0 < Q.scale) (p : ℝ)
    (m : Measure ThresholdPhaseSpace) : packetMeasure Q hr p m =
      ENNReal.ofReal (Q.scale ^ (2 * p - 3)) • Measure.map (packetPhaseHomeo Q hr) m := rfl

/-- Borel evaluation formula for `packetMeasure Q hr p m` on any measurable set
$E \subseteq \mathrm{ThresholdPhaseSpace}$. -/
theorem packetMeasure_apply (Q : ThresholdPacket) (hr : 0 < Q.scale) (p : ℝ)
    (m : Measure ThresholdPhaseSpace) {E : Set ThresholdPhaseSpace} (hE : MeasurableSet E) :
    packetMeasure Q hr p m E =
      ENNReal.ofReal (Q.scale ^ (2 * p - 3)) * m (packetPhaseHomeo Q hr ⁻¹' E) := by
  rw [packetMeasure_def, smul_apply, smul_eq_mul,
    Measure.map_apply (packetPhaseHomeo Q hr).measurable hE]

/-- At the critical exponent $p = 3 / 2$, the prefactor $r^{2p - 3}$ equals $1$, so
`packetMeasure Q hr (3 / 2) m` reduces to the pure pushforward
`Measure.map (packetPhaseHomeo Q hr) m`. -/
@[simp, grind =] theorem packetMeasure_three_halves (Q : ThresholdPacket) (hr : 0 < Q.scale)
    (m : Measure ThresholdPhaseSpace) :
    packetMeasure Q hr (3 / 2) m = Measure.map (packetPhaseHomeo Q hr) m := by
  rw [packetMeasure_def, show (2 : ℝ) * (3 / 2) - 3 = 0 by ring, Real.rpow_zero,
    ENNReal.ofReal_one, one_smul]

private lemma measure_map_smul {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {f : α → β} (hf : Measurable f) (c : ℝ≥0∞) (μ : Measure α) :
    Measure.map f (c • μ) = c • Measure.map f μ := by
  ext E hE; rw [Measure.map_apply hf hE, smul_apply, smul_apply, Measure.map_apply hf hE]

/-- Exact measure renormalization covariance $\mu_2 = \lambda^{2p-3} (\mathcal{A}_{1,2})_\# \mu_1$
for any Borel measure $m$ on `ThresholdPhaseSpace` and positive-scale packets $Q_1, Q_2$. -/
theorem packetMeasure_transition {Q₁ Q₂ : ThresholdPacket} (hr₁ : 0 < Q₁.scale)
    (hr₂ : 0 < Q₂.scale) (p : ℝ) (m : Measure ThresholdPhaseSpace) :
    packetMeasure Q₂ hr₂ p m =
      ENNReal.ofReal (transitionScale Q₁ Q₂ ^ (2 * p - 3)) •
        Measure.map (transitionPhaseHomeo (transitionScale Q₁ Q₂) (div_pos hr₂ hr₁)
          (transitionShift Q₁ Q₂) (transitionTimeShift Q₁ Q₂))
          (packetMeasure Q₁ hr₁ p m) := by
  let A := transitionPhaseHomeo (transitionScale Q₁ Q₂) (div_pos hr₂ hr₁)
    (transitionShift Q₁ Q₂) (transitionTimeShift Q₁ Q₂)
  have hcomp : (packetPhaseHomeo Q₂ hr₂ : ThresholdPhaseSpace → ThresholdPhaseSpace) =
      A ∘ packetPhaseHomeo Q₁ hr₁ := funext (packetPhaseHomeo_eq_trans hr₁ hr₂)
  have hlam_pos : 0 < transitionScale Q₁ Q₂ := transitionScale_pos hr₁ hr₂
  have hscale : Q₂.scale = transitionScale Q₁ Q₂ * Q₁.scale := by
    rw [transitionScale_apply, div_mul_cancel₀ _ hr₁.ne']
  have hrpow : Q₂.scale ^ (2 * p - 3) =
      transitionScale Q₁ Q₂ ^ (2 * p - 3) * Q₁.scale ^ (2 * p - 3) := by
    rw [hscale, Real.mul_rpow hlam_pos.le hr₁.le]
  rw [packetMeasure_def, packetMeasure_def, hcomp,
    ← Measure.map_map A.measurable (packetPhaseHomeo Q₁ hr₁).measurable,
    measure_map_smul A.measurable, smul_smul, hrpow,
    ENNReal.ofReal_mul (Real.rpow_nonneg hlam_pos.le _)]

/-- Critical $p = 3 / 2$ scale-invariant specialization of `packetMeasure_transition`:
$\mu_2 = (\mathcal{A}_{1,2})_\# \mu_1$ with unit prefactor. -/
theorem packetMeasure_transition_three_halves {Q₁ Q₂ : ThresholdPacket} (hr₁ : 0 < Q₁.scale)
    (hr₂ : 0 < Q₂.scale) (m : Measure ThresholdPhaseSpace) :
    packetMeasure Q₂ hr₂ (3 / 2) m =
      Measure.map (transitionPhaseHomeo (transitionScale Q₁ Q₂) (div_pos hr₂ hr₁)
        (transitionShift Q₁ Q₂) (transitionTimeShift Q₁ Q₂))
        (packetMeasure Q₁ hr₁ (3 / 2) m) := by
  rw [packetMeasure_transition hr₁ hr₂ (3 / 2) m, show (2 : ℝ) * (3 / 2) - 3 = 0 by ring,
    Real.rpow_zero, ENNReal.ofReal_one, one_smul]

/-- Normalized packet threshold-dissipation measure
$\mu_Q = r^{2p-3} (\Phi_Q)_\# \mathfrak{m}_p$ attached to `ambientThresholdMeasure ν p t₀ t₁ u`. -/
def packetThresholdMeasure (Q : ThresholdPacket) (hr : 0 < Q.scale) (ν p t₀ t₁ : ℝ)
    (u : Spacetime3 → Vec3) : Measure ThresholdPhaseSpace :=
  packetMeasure Q hr p (ambientThresholdMeasure ν p t₀ t₁ u)
lemma packetThresholdMeasure_def (Q : ThresholdPacket) (hr : 0 < Q.scale) (ν p t₀ t₁ : ℝ)
    (u : Spacetime3 → Vec3) : packetThresholdMeasure Q hr ν p t₀ t₁ u =
      packetMeasure Q hr p (ambientThresholdMeasure ν p t₀ t₁ u) := rfl

/-- Exact renormalization covariance $\mu_2 = \lambda^{2p-3} (\mathcal{A}_{1,2})_\# \mu_1$ for the
normalized Navier–Stokes threshold-dissipation measures `packetThresholdMeasure`. -/
theorem packetThresholdMeasure_transition {Q₁ Q₂ : ThresholdPacket} (hr₁ : 0 < Q₁.scale)
    (hr₂ : 0 < Q₂.scale) (ν p t₀ t₁ : ℝ) (u : Spacetime3 → Vec3) :
    packetThresholdMeasure Q₂ hr₂ ν p t₀ t₁ u =
      ENNReal.ofReal (transitionScale Q₁ Q₂ ^ (2 * p - 3)) •
        Measure.map (transitionPhaseHomeo (transitionScale Q₁ Q₂) (div_pos hr₂ hr₁)
          (transitionShift Q₁ Q₂) (transitionTimeShift Q₁ Q₂))
          (packetThresholdMeasure Q₁ hr₁ ν p t₀ t₁ u) :=
  packetMeasure_transition hr₁ hr₂ p (ambientThresholdMeasure ν p t₀ t₁ u)

/-- Critical $p = 3 / 2$ scale-invariant covariance of `packetThresholdMeasure`. -/
theorem packetThresholdMeasure_transition_three_halves {Q₁ Q₂ : ThresholdPacket}
    (hr₁ : 0 < Q₁.scale) (hr₂ : 0 < Q₂.scale) (ν t₀ t₁ : ℝ) (u : Spacetime3 → Vec3) :
    packetThresholdMeasure Q₂ hr₂ ν (3 / 2) t₀ t₁ u =
      Measure.map (transitionPhaseHomeo (transitionScale Q₁ Q₂) (div_pos hr₂ hr₁)
        (transitionShift Q₁ Q₂) (transitionTimeShift Q₁ Q₂))
        (packetThresholdMeasure Q₁ hr₁ ν (3 / 2) t₀ t₁ u) :=
  packetMeasure_transition_three_halves hr₁ hr₂ (ambientThresholdMeasure ν (3 / 2) t₀ t₁ u)

/-- Local finiteness of `ENNReal.ofReal c • Measure.map e μ` for any homeomorphism `e` and locally
finite Borel measure `μ`. -/
theorem isLocallyFiniteMeasure_smul_map_homeo {X Y : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (c : ℝ) (e : X ≃ₜ Y) (μ : Measure X) [IsLocallyFiniteMeasure μ] :
    IsLocallyFiniteMeasure (ENNReal.ofReal c • Measure.map e μ) := by
  refine ⟨fun y ↦ ?_⟩
  obtain ⟨U, hU_nhds, hU_lt⟩ := μ.finiteAt_nhds (e.symm y)
  obtain ⟨V, hVU, hV_open, hyV⟩ := mem_nhds_iff.mp hU_nhds
  let W : Set Y := e.symm ⁻¹' V
  have hW_open : IsOpen W := hV_open.preimage e.symm.continuous
  refine ⟨W, hW_open.mem_nhds hyV, ?_⟩
  rw [smul_apply, smul_eq_mul, Measure.map_apply e.measurable hW_open.measurableSet]
  have hpre : e ⁻¹' W = V := by ext x; simp [W]
  rw [hpre]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_of_le_of_lt (measure_mono hVU) hU_lt)

/-- Renormalization pushforward operator
$\mu \mapsto \lambda^{2p-3} (\mathcal{A}_{\lambda, a, b})_\# \mu$ bundled on
`RadonMeasure ThresholdPhaseSpace`. -/
def renormRadonMeasure (lam : ℝ) (hlam : 0 < lam) (a : Vec3) (b p : ℝ)
    (μ : RadonMeasure ThresholdPhaseSpace) : RadonMeasure ThresholdPhaseSpace := by
  let ν : Measure ThresholdPhaseSpace :=
    ENNReal.ofReal (lam ^ (2 * p - 3)) • Measure.map (transitionPhaseHomeo lam hlam a b) μ.toMeasure
  have hlf : IsLocallyFiniteMeasure ν :=
    isLocallyFiniteMeasure_smul_map_homeo (lam ^ (2 * p - 3))
      (transitionPhaseHomeo lam hlam a b) μ.toMeasure
  exact ⟨ν, hlf, inferInstance⟩

lemma renormRadonMeasure_def (lam : ℝ) (hlam : 0 < lam) (a : Vec3) (b p : ℝ)
    (μ : RadonMeasure ThresholdPhaseSpace) :
    (renormRadonMeasure lam hlam a b p μ).toMeasure =
      ENNReal.ofReal (lam ^ (2 * p - 3)) •
        Measure.map (transitionPhaseHomeo lam hlam a b) μ.toMeasure := rfl
@[simp, grind =] lemma toMeasure_renormRadonMeasure (lam : ℝ) (hlam : 0 < lam) (a : Vec3)
    (b p : ℝ) (μ : RadonMeasure ThresholdPhaseSpace) :
    (renormRadonMeasure lam hlam a b p μ).toMeasure =
      ENNReal.ofReal (lam ^ (2 * p - 3)) •
        Measure.map (transitionPhaseHomeo lam hlam a b) μ.toMeasure := rfl

/-- Continuity of `renormRadonMeasure lam hlam a b p` in the weak-* topology on
`RadonMeasure ThresholdPhaseSpace`. -/
theorem continuous_renormRadonMeasure (lam : ℝ) (hlam : 0 < lam) (a : Vec3) (b p : ℝ) :
    Continuous (renormRadonMeasure lam hlam a b p) := by
  rw [continuous_iff_continuousAt]; intro μ₀
  rw [ContinuousAt, tendsto_radonMeasure_iff]; intro f
  let g : C_c(ThresholdPhaseSpace, ℝ) :=
    ⟨f.toContinuousMap.comp ⟨transitionPhaseHomeo lam hlam a b,
      (transitionPhaseHomeo lam hlam a b).continuous⟩,
      f.hasCompactSupport.comp_homeomorph (transitionPhaseHomeo lam hlam a b)⟩
  have hint_eq : ∀ μ : RadonMeasure ThresholdPhaseSpace,
      ∫ y, f y ∂(renormRadonMeasure lam hlam a b p μ).toMeasure =
        lam ^ (2 * p - 3) * ∫ x, g x ∂μ.toMeasure := fun μ ↦ by
    rw [toMeasure_renormRadonMeasure, integral_smul_measure,
      ENNReal.toReal_ofReal (Real.rpow_nonneg hlam.le _), smul_eq_mul,
      integral_map (transitionPhaseHomeo lam hlam a b).measurable.aemeasurable
        (map_continuous f).aestronglyMeasurable]
    rfl
  simp_rw [hint_eq]
  exact (continuous_const.mul (continuous_integral_radonMeasure g)).continuousAt (x := μ₀)

/-- Normalized packet threshold-dissipation Radon measure $\mu_Q$ on `ThresholdPhaseSpace` for a
$C^2$ velocity field $u$ and positive-scale packet $Q$. -/
def packetThresholdRadonMeasure (Q : ThresholdPacket) (hr : 0 < Q.scale) (ν p t₀ t₁ : ℝ)
    (u : Spacetime3 → Vec3) (hu : ContDiff ℝ 2 u) : RadonMeasure ThresholdPhaseSpace := by
  have := isLocallyFiniteMeasure_ambientThresholdMeasure
    (ν := ν) (p := p) (t₀ := t₀) (t₁ := t₁) hu
  have hlf : IsLocallyFiniteMeasure (packetThresholdMeasure Q hr ν p t₀ t₁ u) :=
    isLocallyFiniteMeasure_smul_map_homeo (Q.scale ^ (2 * p - 3)) (packetPhaseHomeo Q hr)
      (ambientThresholdMeasure ν p t₀ t₁ u)
  exact ⟨packetThresholdMeasure Q hr ν p t₀ t₁ u, hlf, inferInstance⟩

lemma packetThresholdRadonMeasure_def (Q : ThresholdPacket) (hr : 0 < Q.scale) (ν p t₀ t₁ : ℝ)
    (u : Spacetime3 → Vec3) (hu : ContDiff ℝ 2 u) :
    (packetThresholdRadonMeasure Q hr ν p t₀ t₁ u hu).toMeasure =
      packetThresholdMeasure Q hr ν p t₀ t₁ u := rfl
@[simp, grind =] lemma toMeasure_packetThresholdRadonMeasure (Q : ThresholdPacket)
    (hr : 0 < Q.scale) (ν p t₀ t₁ : ℝ) (u : Spacetime3 → Vec3) (hu : ContDiff ℝ 2 u) :
    (packetThresholdRadonMeasure Q hr ν p t₀ t₁ u hu).toMeasure =
      packetThresholdMeasure Q hr ν p t₀ t₁ u := rfl

/-- Exact Radon-measure covariance for `packetThresholdRadonMeasure` across positive-scale packets
$Q_1$ and $Q_2$. -/
theorem packetThresholdRadonMeasure_transition {Q₁ Q₂ : ThresholdPacket} (hr₁ : 0 < Q₁.scale)
    (hr₂ : 0 < Q₂.scale) (ν p t₀ t₁ : ℝ) {u : Spacetime3 → Vec3} (hu : ContDiff ℝ 2 u) :
    packetThresholdRadonMeasure Q₂ hr₂ ν p t₀ t₁ u hu =
      renormRadonMeasure (transitionScale Q₁ Q₂) (transitionScale_pos hr₁ hr₂)
        (transitionShift Q₁ Q₂) (transitionTimeShift Q₁ Q₂) p
        (packetThresholdRadonMeasure Q₁ hr₁ ν p t₀ t₁ u hu) := by
  apply RadonMeasure.toMeasure_injective
  rw [toMeasure_packetThresholdRadonMeasure, toMeasure_renormRadonMeasure,
    toMeasure_packetThresholdRadonMeasure]
  exact packetThresholdMeasure_transition hr₁ hr₂ ν p t₀ t₁ u

/-- Critical $p = 3 / 2$ scale-invariant Radon-measure covariance of
`packetThresholdRadonMeasure`. -/
theorem packetThresholdRadonMeasure_transition_three_halves {Q₁ Q₂ : ThresholdPacket}
    (hr₁ : 0 < Q₁.scale) (hr₂ : 0 < Q₂.scale) (ν t₀ t₁ : ℝ) {u : Spacetime3 → Vec3}
    (hu : ContDiff ℝ 2 u) :
    (packetThresholdRadonMeasure Q₂ hr₂ ν (3 / 2) t₀ t₁ u hu).toMeasure =
      Measure.map (transitionPhaseHomeo (transitionScale Q₁ Q₂) (div_pos hr₂ hr₁)
        (transitionShift Q₁ Q₂) (transitionTimeShift Q₁ Q₂))
        (packetThresholdRadonMeasure Q₁ hr₁ ν (3 / 2) t₀ t₁ u hu).toMeasure :=
  packetThresholdMeasure_transition_three_halves hr₁ hr₂ ν t₀ t₁ u

/-- Affine-parabolic renormalization operator on `DecoratedState` acting simultaneously on velocity,
pressure modulo functions of time, and the threshold Radon measure at exponent $p$. -/
def transitionDecoratedState (lam : ℝ) (hlam : 0 < lam) (a : Vec3) (b p : ℝ)
    (S : DecoratedState) : DecoratedState :=
  (packetVelCM ⟨a, b, lam⟩ (DecoratedState.vel S) (DecoratedState.vel S).continuous,
    renormPressClass lam (a, b) (DecoratedState.pressClass S),
    renormRadonMeasure lam hlam a b p (DecoratedState.mu S))
lemma transitionDecoratedState_def (lam : ℝ) (hlam : 0 < lam) (a : Vec3) (b p : ℝ)
    (S : DecoratedState) : transitionDecoratedState lam hlam a b p S =
      (packetVelCM ⟨a, b, lam⟩ (DecoratedState.vel S) (DecoratedState.vel S).continuous,
        renormPressClass lam (a, b) (DecoratedState.pressClass S),
        renormRadonMeasure lam hlam a b p (DecoratedState.mu S)) := rfl
@[simp, grind =] lemma vel_transitionDecoratedState (lam : ℝ) (hlam : 0 < lam) (a : Vec3)
    (b p : ℝ) (S : DecoratedState) :
    DecoratedState.vel (transitionDecoratedState lam hlam a b p S) =
      packetVelCM ⟨a, b, lam⟩ (DecoratedState.vel S) (DecoratedState.vel S).continuous := rfl
@[simp, grind =] lemma pressClass_transitionDecoratedState (lam : ℝ) (hlam : 0 < lam) (a : Vec3)
    (b p : ℝ) (S : DecoratedState) :
    DecoratedState.pressClass (transitionDecoratedState lam hlam a b p S) =
      renormPressClass lam (a, b) (DecoratedState.pressClass S) := rfl
@[simp, grind =] lemma mu_transitionDecoratedState (lam : ℝ) (hlam : 0 < lam) (a : Vec3)
    (b p : ℝ) (S : DecoratedState) :
    DecoratedState.mu (transitionDecoratedState lam hlam a b p S) =
      renormRadonMeasure lam hlam a b p (DecoratedState.mu S) := rfl

/-- Continuity of `transitionDecoratedState lam hlam a b p` on `DecoratedState`. -/
theorem continuous_transitionDecoratedState (lam : ℝ) (hlam : 0 < lam) (a : Vec3) (b p : ℝ) :
    Continuous (transitionDecoratedState lam hlam a b p) := by
  have hvel : Continuous (fun U : C(Spacetime3, Vec3) ↦
      packetVelCM ⟨a, b, lam⟩ U U.continuous) := by
    rw [show (fun U : C(Spacetime3, Vec3) ↦ packetVelCM ⟨a, b, lam⟩ U U.continuous) =
      fun U ↦ lam • U.comp ⟨packetCoord ⟨a, b, lam⟩, continuous_packetCoord ⟨a, b, lam⟩⟩
        from by ext U z i; rfl]
    exact (continuous_const (y := lam)).smul
      (ContinuousMap.continuous_precomp ⟨packetCoord ⟨a, b, lam⟩, continuous_packetCoord _⟩)
  exact (hvel.comp continuous_decoratedState_vel).prodMk
    (((continuous_renormPressClass lam (a, b)).comp continuous_decoratedState_pressClass).prodMk
      ((continuous_renormRadonMeasure lam hlam a b p).comp continuous_decoratedState_mu))

/-- Concrete decorated renormalization state $\mathbf{S}_Q = (U_Q, [P_Q], \mu_Q)$ attached to a
positive-scale packet $Q$ of a $C^2$ velocity field $u$ and continuous pressure field $\pi$. -/
def packetDecoratedState (Q : ThresholdPacket) (hr : 0 < Q.scale) (ν p t₀ t₁ : ℝ)
    (u : Spacetime3 → Vec3) (hu : ContDiff ℝ 2 u) (π : C(Spacetime3, ℝ)) : DecoratedState :=
  (packetVelCM Q u hu.continuous, packetPressClass Q π,
    packetThresholdRadonMeasure Q hr ν p t₀ t₁ u hu)
lemma packetDecoratedState_def (Q : ThresholdPacket) (hr : 0 < Q.scale) (ν p t₀ t₁ : ℝ)
    (u : Spacetime3 → Vec3) (hu : ContDiff ℝ 2 u) (π : C(Spacetime3, ℝ)) :
    packetDecoratedState Q hr ν p t₀ t₁ u hu π =
      (packetVelCM Q u hu.continuous, packetPressClass Q π,
        packetThresholdRadonMeasure Q hr ν p t₀ t₁ u hu) := rfl
@[simp, grind =] lemma vel_packetDecoratedState (Q : ThresholdPacket) (hr : 0 < Q.scale)
    (ν p t₀ t₁ : ℝ) (u : Spacetime3 → Vec3) (hu : ContDiff ℝ 2 u) (π : C(Spacetime3, ℝ)) :
    DecoratedState.vel (packetDecoratedState Q hr ν p t₀ t₁ u hu π) =
      packetVelCM Q u hu.continuous := rfl
@[simp, grind =] lemma pressClass_packetDecoratedState (Q : ThresholdPacket) (hr : 0 < Q.scale)
    (ν p t₀ t₁ : ℝ) (u : Spacetime3 → Vec3) (hu : ContDiff ℝ 2 u) (π : C(Spacetime3, ℝ)) :
    DecoratedState.pressClass (packetDecoratedState Q hr ν p t₀ t₁ u hu π) =
      packetPressClass Q π := rfl
@[simp, grind =] lemma mu_packetDecoratedState (Q : ThresholdPacket) (hr : 0 < Q.scale)
    (ν p t₀ t₁ : ℝ) (u : Spacetime3 → Vec3) (hu : ContDiff ℝ 2 u) (π : C(Spacetime3, ℝ)) :
    DecoratedState.mu (packetDecoratedState Q hr ν p t₀ t₁ u hu π) =
      packetThresholdRadonMeasure Q hr ν p t₀ t₁ u hu := rfl

/-- Exact full decorated-state covariance
$\mathbf{S}_{Q_2} = \mathcal{R}_{Q_1, Q_2}(\mathbf{S}_{Q_1})$ across consecutive positive-scale
packets $Q_1, Q_2$ of a $C^2$ velocity field $u$ and continuous pressure field $\pi$. -/
theorem packetDecoratedState_transition {Q₁ Q₂ : ThresholdPacket} (hr₁ : 0 < Q₁.scale)
    (hr₂ : 0 < Q₂.scale) (ν p t₀ t₁ : ℝ) {u : Spacetime3 → Vec3} (hu : ContDiff ℝ 2 u)
    (π : C(Spacetime3, ℝ)) :
    packetDecoratedState Q₂ hr₂ ν p t₀ t₁ u hu π =
      transitionDecoratedState (transitionScale Q₁ Q₂) (transitionScale_pos hr₁ hr₂)
        (transitionShift Q₁ Q₂) (transitionTimeShift Q₁ Q₂) p
        (packetDecoratedState Q₁ hr₁ ν p t₀ t₁ u hu π) :=
  DecoratedState.ext (ContinuousMap.ext fun ⟨Y, S⟩ ↦ packetVel_transition hr₁.ne' u Y S)
    (packetPressClass_transition hr₁.ne' π)
    (packetThresholdRadonMeasure_transition hr₁ hr₂ ν p t₀ t₁ hu)

/-! ### 4. Nonzero palinstrophy threshold measure and stationary law on Chandrasekhar–Kendall -/

private lemma contDiff_one_vorticity_of_two {u : Spacetime3 → Vec3} (hu : ContDiff ℝ 2 u) :
    ContDiff ℝ 1 (vorticity u) := by
  have heq : vorticity u = fun w : Spacetime3 ↦ WithLp.toLp 2 fun m ↦
      fderiv ℝ (fun y ↦ u (y, w.2) (curlIndexPair m).2) w.1 (single (curlIndexPair m).1 1) -
        fderiv ℝ (fun y ↦ u (y, w.2) (curlIndexPair m).1) w.1 (single (curlIndexPair m).2 1) :=
    funext fun w ↦ (vorticity_def u w).trans (vecCurl_def (fun x ↦ u (x, w.2)) w.1)
  rw [heq]
  refine (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 ↦ ℝ).symm.contDiff.comp
    (contDiff_pi.mpr fun m ↦ ?_)
  have hsf : ∀ (k a : Fin 3) (w : Spacetime3), fderiv ℝ (fun y ↦ u (y, w.2) k) w.1 (single a 1) =
      fderiv ℝ (fun q : Spacetime3 ↦ u q k) w (single a 1, 0) := fun k a w ↦ by
    have hc : HasFDerivAt (fun y : Vec3 ↦ (y, w.2)) (ContinuousLinearMap.inl ℝ Vec3 ℝ) w.1 :=
      (hasFDerivAt_id w.1).prodMk (hasFDerivAt_const w.2 w.1)
    exact congr_arg (· (single a 1)) (((((proj k : Vec3 →L[ℝ] ℝ).contDiff.comp hu).differentiable
      (by norm_num) w).hasFDerivAt).comp w.1 hc).fderiv
  simp_rw [hsf]
  exact (((((proj _ : Vec3 →L[ℝ] ℝ).contDiff.comp hu).fderiv_right (m := 1)
      (by norm_num)).clm_apply contDiff_const).sub
    ((((proj _ : Vec3 →L[ℝ] ℝ).contDiff.comp hu).fderiv_right (m := 1)
      (by norm_num)).clm_apply contDiff_const))

private lemma continuous_velGradNormSq_vorticity_of_two {u : Spacetime3 → Vec3}
    (hu : ContDiff ℝ 2 u) :
    Continuous (fun z ↦ velGradNormSq (spatialVelGrad (vorticity u) z)) := by
  have hω := contDiff_one_vorticity_of_two hu
  have hentry : ∀ i j : Fin 3, Continuous (fun z ↦ spatialVelGrad (vorticity u) z i j) :=
    fun i j ↦ by
      have heq : (fun z : Spacetime3 ↦ spatialVelGrad (vorticity u) z i j) =
          fun z ↦ fderiv ℝ (fun p : Spacetime3 ↦ vorticity u p i) z (single j 1, 0) :=
        funext fun z ↦ by
          rw [spatialVelGrad_apply, gradient_apply_eq_fderiv]
          have hc : HasFDerivAt (fun y : Vec3 ↦ (y, z.2))
              (ContinuousLinearMap.inl ℝ Vec3 ℝ) z.1 :=
            (hasFDerivAt_id z.1).prodMk (hasFDerivAt_const z.2 z.1)
          exact congr_arg (· (single j 1))
            (((((proj i : Vec3 →L[ℝ] ℝ).contDiff.comp hω).differentiable one_ne_zero z).hasFDerivAt)
              |>.comp z.1 hc).fderiv
      rw [heq]
      exact ((((proj i : Vec3 →L[ℝ] ℝ).contDiff.comp hω).fderiv_right (m := 0)
        (by norm_num)).clm_apply contDiff_const).continuous
  have hsum : (fun z ↦ velGradNormSq (spatialVelGrad (vorticity u) z)) =
      fun z ↦ ∑ i : Fin 3, ∑ j : Fin 3, spatialVelGrad (vorticity u) z i j ^ 2 :=
    funext fun _ ↦ velGradNormSq_apply _
  rw [hsum]; simp_rw [Fin.sum_univ_three]; fun_prop

private lemma exists_pos_velGradNormSq_vorticity_of_decay {t₀ t₁ : ℝ} {u : Spacetime3 → Vec3}
    (ht : t₀ ≤ t₁) (hu : ContDiff ℝ 2 u) (hne : vorticity u (0, t₀) ≠ 0)
    (hdecay : HasUniformVorticityDecayOn t₀ t₁ u) :
    ∃ x₀ : Vec3, 0 < velGradNormSq (spatialVelGrad (vorticity u) (x₀, t₀)) := by
  by_contra hnone; push Not at hnone
  let ω₀ : Vec3 → Vec3 := fun x ↦ vorticity u (x, t₀)
  have hω₀_diff : Differentiable ℝ ω₀ :=
    ((contDiff_one_vorticity_of_two hu).comp (contDiff_id.prodMk contDiff_const)).differentiable
      one_ne_zero
  have hfderiv_zero : ∀ x : Vec3, fderiv ℝ ω₀ x = 0 := fun x ↦ by
    have hsq0 : velGradNormSq (spatialGradVec ω₀ x) = 0 := by
      have hle := hnone x; rw [spatialVelGrad_eq_spatialGradVec] at hle
      exact le_antisymm hle (velGradNormSq_nonneg _)
    have hentry0 : ∀ i j : Fin 3, fderiv ℝ ω₀ x (single j 1) i = 0 := fun i j ↦ by
      rw [← spatialGradVec_apply_eq_fderiv (hω₀_diff x) i j]
      have hle_sum : spatialGradVec ω₀ x i j ^ 2 ≤ velGradNormSq (spatialGradVec ω₀ x) := by
        rw [velGradNormSq_apply]
        exact (Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)).trans
          (Finset.single_le_sum (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
            (Finset.mem_univ i))
      rw [hsq0] at hle_sum; exact sq_eq_zero_iff.mp (le_antisymm hle_sum (sq_nonneg _))
    ext v i
    have hv : v = ∑ j : Fin 3, v j • single j (1 : ℝ) := by
      ext k; rw [Fin.sum_univ_three]; fin_cases k <;> simp
    have hlin : fderiv ℝ ω₀ x v = ∑ j : Fin 3, v j • fderiv ℝ ω₀ x (single j 1) := by
      conv_lhs => rw [hv]
      rw [map_sum]; simp_rw [map_smul]
    rw [hlin, Fin.sum_univ_three]; simp [hentry0 i]
  have hconst : ∀ x : Vec3, ω₀ x = ω₀ 0 := fun x ↦
    is_const_of_fderiv_eq_zero hω₀_diff hfderiv_zero x 0
  obtain ⟨R, hR_pos, hR_bound⟩ :=
    hasUniformVorticityDecayOn_iff.mp hdecay (‖ω₀ 0‖ / 2) (half_pos (norm_pos_iff.mpr hne))
  let xR : Vec3 := R • single (0 : Fin 3) (1 : ℝ)
  have hxR_norm : R ≤ ‖xR‖ := by
    dsimp [xR]; rw [norm_smul, Real.norm_of_nonneg hR_pos.le, PiLp.norm_single, norm_one, mul_one]
  have hle_half : ‖ω₀ xR‖ ≤ ‖ω₀ 0‖ / 2 := by
    simpa [ω₀, vorticityMag_def] using hR_bound xR hxR_norm t₀ ⟨le_rfl, ht⟩
  rw [hconst xR] at hle_half; linarith [norm_pos_iff.mpr hne]

/-- Every $C^2$ velocity field $u$ on $\mathbb{R}^3 \times [t_0, t_1]$ ($t_0 < t_1$, $\nu > 0$)
with $\omega(0, t_0) \ne 0$ and uniform spatial decay of vorticity has strictly positive total
palinstrophy threshold measure `0 < ambientThresholdMeasure ν 2 t₀ t₁ u univ`. -/
theorem ambientThresholdMeasure_two_univ_pos_of_decay {ν t₀ t₁ : ℝ} {u : Spacetime3 → Vec3}
    (hν : 0 < ν) (ht : t₀ < t₁) (hu : ContDiff ℝ 2 u) (hne : vorticity u (0, t₀) ≠ 0)
    (hdecay : HasUniformVorticityDecayOn t₀ t₁ u) :
    0 < ambientThresholdMeasure ν 2 t₀ t₁ u univ := by
  rw [ambientThresholdMeasure_apply MeasurableSet.univ, preimage_univ,
    thresholdMeasure_two_univ_eq hν.le hu]
  obtain ⟨x₀, hx₀⟩ := exists_pos_velGradNormSq_vorticity_of_decay ht.le hu hne hdecay
  let g : Spacetime3 → ℝ := fun z ↦ velGradNormSq (spatialVelGrad (vorticity u) z)
  have hg_cont : Continuous g := continuous_velGradNormSq_vorticity_of_two hu
  let c : ℝ := g (x₀, t₀) / 2
  have hc_pos : 0 < c := half_pos hx₀
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.continuousAt_iff.mp hg_cont.continuousAt c hc_pos
  let r : ℝ := min (δ / 2) ((t₁ - t₀) / 2)
  have hr_pos : 0 < r := lt_min (half_pos hδ_pos) (half_pos (sub_pos.mpr ht))
  let W : Set Spacetime3 := Metric.ball x₀ r ×ˢ Icc t₀ (t₀ + r)
  have hW_meas : MeasurableSet W := isOpen_ball.measurableSet.prod measurableSet_Icc
  have hW_sub : W ⊆ spacetimeSlab t₀ t₁ := fun z ⟨_, hzt⟩ ↦ by
    rw [mem_spacetimeSlab_iff]
    exact ⟨hzt.1, by linarith [hzt.2, min_le_right (δ / 2) ((t₁ - t₀) / 2)]⟩
  have hg_ge : ∀ z ∈ W, ENNReal.ofReal c ≤ ENNReal.ofReal (g z) := fun z ⟨hzx, hzt⟩ ↦ by
    have hr_δ : r ≤ δ / 2 := min_le_left _ _
    have hdist : dist z (x₀, t₀) < δ := by
      rw [Prod.dist_eq]; refine max_lt (hzx.trans (by linarith)) ?_
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hzt.1)]; linarith [hzt.2]
    have hlt := hδ_ball hdist; rw [Real.dist_eq] at hlt
    exact ENNReal.ofReal_le_ofReal (by dsimp [c] at hlt ⊢; linarith [(abs_lt.mp hlt).1])
  have hvol_pos : 0 < volume W := by
    dsimp [W]; rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, add_sub_cancel_left]
    exact ENNReal.mul_pos (Metric.measure_ball_pos volume x₀ hr_pos).ne'
      (ENNReal.ofReal_pos.mpr hr_pos).ne'
  have hint_pos : 0 < ∫⁻ z in spacetimeSlab t₀ t₁, ENNReal.ofReal (g z) := calc
    (0 : ℝ≥0∞) < ENNReal.ofReal c * volume W :=
        ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hc_pos).ne' hvol_pos.ne'
    _ = ∫⁻ _ in W, ENNReal.ofReal c := (setLIntegral_const W (ENNReal.ofReal c)).symm
    _ ≤ ∫⁻ z in W, ENNReal.ofReal (g z) := setLIntegral_mono' hW_meas hg_ge
    _ ≤ ∫⁻ z in spacetimeSlab t₀ t₁, ENNReal.ofReal (g z) := lintegral_mono_set hW_sub
  exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hν).ne' hint_pos.ne'

/-- On the smooth decaying three-dimensional Chandrasekhar–Kendall Navier–Stokes flow
`(ckVel 1, ckPress 1)` on `[0, 1]` at $p = 2$, the ambient threshold-dissipation measure has
strictly positive total mass: `0 < ambientThresholdMeasure 1 2 0 1 (ckVel 1) univ`. -/
theorem ambientThresholdMeasure_ckVel_two_univ_pos :
    0 < ambientThresholdMeasure 1 2 0 1 (ckVel 1) univ :=
  ambientThresholdMeasure_two_univ_pos_of_decay zero_lt_one zero_lt_one
    ((isSmoothNavierStokesOn_iff.mp (isSmoothNavierStokesOn_ckVel 1 0 1)).1.of_le (by simp))
    (vorticity_ckVel_zero_ne_zero 1) (hasUniformVorticityDecayOn_ckVel 1 0 1)

/-- By inner regularity of `ambientThresholdMeasure`, there exist a compact reference chamber
`Kstar : Set ThresholdPhaseSpace` and a strictly positive threshold margin `0 < qstar` such that
`ENNReal.ofReal qstar ≤ ambientThresholdMeasure 1 2 0 1 (ckVel 1) Kstar`. -/
theorem exists_compact_pos_ambientThresholdMeasure_ckVel :
    ∃ (Kstar : Set ThresholdPhaseSpace) (qstar : ℝ),
      IsCompact Kstar ∧ 0 < qstar ∧
      ENNReal.ofReal qstar ≤ ambientThresholdMeasure 1 2 0 1 (ckVel 1) Kstar := by
  have hu2 : ContDiff ℝ 2 (ckVel 1) :=
    (isSmoothNavierStokesOn_iff.mp (isSmoothNavierStokesOn_ckVel 1 0 1)).1.of_le (by simp)
  obtain ⟨Kstar, -, hKstar, hpos⟩ :=
    (regular_ambientThresholdMeasure (ν := 1) (p := 2) (t₀ := 0) (t₁ := 1) hu2).innerRegular
      isOpen_univ 0 ambientThresholdMeasure_ckVel_two_univ_pos
  have hfin := ambientThresholdMeasure_isCompact_lt_top (ν := 1) (p := 2) (t₀ := 0) (t₁ := 1)
    hu2 hKstar
  exact ⟨Kstar, (ambientThresholdMeasure 1 2 0 1 (ckVel 1) Kstar).toReal, hKstar,
    ENNReal.toReal_pos hpos.ne' hfin.ne, (ENNReal.ofReal_toReal hfin.ne).le⟩

private def packetOfPhaseParam (q : ThresholdPhaseSpace) : ThresholdPacket :=
  ⟨q.1, q.2.1, (q.2.2 : ℝ)⟩
@[simp] private lemma scale_packetOfPhaseParam (q : ThresholdPhaseSpace) :
    (packetOfPhaseParam q).scale = (q.2.2 : ℝ) := rfl
private lemma scale_packetOfPhaseParam_pos (q : ThresholdPhaseSpace) :
    0 < (packetOfPhaseParam q).scale := q.2.2.2

private lemma continuous_packetPhaseHomeo_uncurry :
    Continuous (fun qx : ThresholdPhaseSpace × ThresholdPhaseSpace ↦
      packetPhaseHomeo (packetOfPhaseParam qx.1) (scale_packetOfPhaseParam_pos qx.1) qx.2) := by
  let rc : Continuous (fun qx : ThresholdPhaseSpace × ThresholdPhaseSpace ↦ (qx.1.2.2 : ℝ)) :=
    continuous_subtype_val.comp (continuous_snd.comp (continuous_snd.comp continuous_fst))
  exact ((rc.inv₀ fun qx ↦ qx.1.2.2.2.ne').smul
    ((continuous_fst.comp continuous_snd).sub (continuous_fst.comp continuous_fst))).prodMk
    ((((rc.pow 2).inv₀ fun qx ↦ pow_ne_zero 2 qx.1.2.2.2.ne').mul
      ((continuous_fst.comp (continuous_snd.comp continuous_snd)).sub
        (continuous_fst.comp (continuous_snd.comp continuous_fst)))).prodMk
      (((rc.pow 2).mul (continuous_subtype_val.comp
        (continuous_snd.comp (continuous_snd.comp continuous_snd)))).subtype_mk _))

private lemma continuous_packetPhaseHomeo_symm_uncurry :
    Continuous (fun qy : ThresholdPhaseSpace × ThresholdPhaseSpace ↦
      (packetPhaseHomeo (packetOfPhaseParam qy.1)
        (scale_packetOfPhaseParam_pos qy.1)).symm qy.2) := by
  let rc : Continuous (fun qy : ThresholdPhaseSpace × ThresholdPhaseSpace ↦ (qy.1.2.2 : ℝ)) :=
    continuous_subtype_val.comp (continuous_snd.comp (continuous_snd.comp continuous_fst))
  exact ((continuous_fst.comp continuous_fst).add
    (rc.smul (continuous_fst.comp continuous_snd))).prodMk
    (((continuous_fst.comp (continuous_snd.comp continuous_fst)).add
      ((rc.pow 2).mul (continuous_fst.comp (continuous_snd.comp continuous_snd)))).prodMk
      ((((rc.pow 2).inv₀ fun qy ↦ pow_ne_zero 2 qy.1.2.2.2.ne').mul
        (continuous_subtype_val.comp
          (continuous_snd.comp (continuous_snd.comp continuous_snd)))).subtype_mk _))

private theorem continuous_packetDecoratedState_param (ν p t₀ t₁ : ℝ) {u : Spacetime3 → Vec3}
    (hu : ContDiff ℝ 2 u) (π : C(Spacetime3, ℝ)) :
    Continuous (fun q : ThresholdPhaseSpace ↦
      packetDecoratedState (packetOfPhaseParam q) (scale_packetOfPhaseParam_pos q)
        ν p t₀ t₁ u hu π) := by
  have hvel : Continuous (fun q : ThresholdPhaseSpace ↦
      packetVelCM (packetOfPhaseParam q) u hu.continuous) := by
    refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    change Continuous fun qz : ThresholdPhaseSpace × Spacetime3 ↦
      (qz.1.2.2 : ℝ) • u (qz.1.1 + (qz.1.2.2 : ℝ) • qz.2.1,
        qz.1.2.1 + (qz.1.2.2 : ℝ) ^ 2 * qz.2.2)
    have hu_c := hu.continuous; fun_prop
  have hpress : Continuous (fun q : ThresholdPhaseSpace ↦
      packetPressClass (packetOfPhaseParam q) π) := by
    have hcm : Continuous (fun q : ThresholdPhaseSpace ↦
        packetPressCM (packetOfPhaseParam q) π π.continuous) := by
      refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
      change Continuous fun qz : ThresholdPhaseSpace × Spacetime3 ↦
        (qz.1.2.2 : ℝ) ^ 2 * π (qz.1.1 + (qz.1.2.2 : ℝ) • qz.2.1,
          qz.1.2.1 + (qz.1.2.2 : ℝ) ^ 2 * qz.2.2)
      fun_prop
    have heq : (fun q : ThresholdPhaseSpace ↦ packetPressClass (packetOfPhaseParam q) π) =
        mkPressureClass ∘ fun q ↦ packetPressCM (packetOfPhaseParam q) π π.continuous :=
      funext fun q ↦ packetPressClass_eq_mkPressureClass (packetOfPhaseParam q) π
    rw [heq]; exact continuous_mkPressureClass.comp hcm
  have hmu : Continuous (fun q : ThresholdPhaseSpace ↦
      packetThresholdRadonMeasure (packetOfPhaseParam q) (scale_packetOfPhaseParam_pos q)
        ν p t₀ t₁ u hu) := by
    rw [continuous_iff_seqContinuous]; intro qs q₀ hqs
    rw [tendsto_radonMeasure_iff]; intro f
    let m : Measure ThresholdPhaseSpace := ambientThresholdMeasure ν p t₀ t₁ u
    have := isLocallyFiniteMeasure_ambientThresholdMeasure
      (ν := ν) (p := p) (t₀ := t₀) (t₁ := t₁) hu
    have hint_eq : ∀ q : ThresholdPhaseSpace,
        ∫ y, f y ∂(packetThresholdRadonMeasure (packetOfPhaseParam q)
          (scale_packetOfPhaseParam_pos q) ν p t₀ t₁ u hu).toMeasure =
          (q.2.2 : ℝ) ^ (2 * p - 3) *
            ∫ x, f (packetPhaseHomeo (packetOfPhaseParam q)
              (scale_packetOfPhaseParam_pos q) x) ∂m := fun q ↦ by
      rw [toMeasure_packetThresholdRadonMeasure, packetThresholdMeasure_def, packetMeasure_def,
        integral_smul_measure, scale_packetOfPhaseParam,
        ENNReal.toReal_ofReal (Real.rpow_nonneg q.2.2.2.le _), smul_eq_mul,
        integral_map (packetPhaseHomeo (packetOfPhaseParam q)
          (scale_packetOfPhaseParam_pos q)).measurable.aemeasurable
          (map_continuous f).aestronglyMeasurable]
    dsimp only [Function.comp_def]; simp_rw [hint_eq]
    have hscale_tendsto : Tendsto (fun n ↦ ((qs n).2.2 : ℝ) ^ (2 * p - 3)) atTop
        (𝓝 ((q₀.2.2 : ℝ) ^ (2 * p - 3))) :=
      (ContinuousAt.rpow_const continuousAt_id (Or.inl q₀.2.2.2.ne')).tendsto.comp
        ((continuous_subtype_val.comp (continuous_snd.comp continuous_snd)).tendsto q₀ |>.comp hqs)
    refine hscale_tendsto.mul ?_
    let L : Set ThresholdPhaseSpace :=
      (fun qy : ThresholdPhaseSpace × ThresholdPhaseSpace ↦
        (packetPhaseHomeo (packetOfPhaseParam qy.1) (scale_packetOfPhaseParam_pos qy.1)).symm qy.2)
        '' (insert q₀ (range qs) ×ˢ tsupport (f : ThresholdPhaseSpace → ℝ))
    have hL_compact : IsCompact L :=
      (hqs.isCompact_insert_range.prod f.hasCompactSupport).image
        continuous_packetPhaseHomeo_symm_uncurry
    let Mf : ℝ := ‖f.toBoundedContinuousFunction‖
    refine tendsto_integral_of_dominated_convergence (L.indicator fun _ ↦ Mf)
      (fun n ↦ ((map_continuous f).comp (packetPhaseHomeo _ _).continuous).aestronglyMeasurable)
      ?hdom (fun n ↦ ae_of_all _ fun x ↦ ?hbound) (ae_of_all _ fun x ↦ ?hlim)
    case hdom =>
      refine ⟨(measurable_const.indicator hL_compact.isClosed.measurableSet).aestronglyMeasurable,
        ?_⟩
      rw [hasFiniteIntegral_iff_norm]
      calc ∫⁻ x, ENNReal.ofReal ‖L.indicator (fun _ ↦ Mf) x‖ ∂m
          ≤ ∫⁻ _ in L, ENNReal.ofReal Mf ∂m := by
            rw [← lintegral_indicator hL_compact.isClosed.measurableSet]
            refine lintegral_mono fun x ↦ ?_
            by_cases hx : x ∈ L
            · rw [indicator_of_mem hx, indicator_of_mem hx, Real.norm_eq_abs,
                abs_of_nonneg (norm_nonneg f.toBoundedContinuousFunction)]
            · simp [hx]
        _ = ENNReal.ofReal Mf * m L := setLIntegral_const L _
        _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hL_compact.measure_lt_top
    case hbound =>
      let y := packetPhaseHomeo (packetOfPhaseParam (qs n)) (scale_packetOfPhaseParam_pos (qs n)) x
      by_cases hy : y ∈ tsupport (f : ThresholdPhaseSpace → ℝ)
      · have hxL : x ∈ L := ⟨(qs n, y), ⟨Or.inr ⟨n, rfl⟩, hy⟩,
          (packetPhaseHomeo (packetOfPhaseParam (qs n))
            (scale_packetOfPhaseParam_pos (qs n))).symm_apply_apply x⟩
        rw [indicator_of_mem hxL]
        exact BoundedContinuousFunction.norm_coe_le_norm f.toBoundedContinuousFunction y
      · rw [image_eq_zero_of_notMem_tsupport hy, norm_zero]
        exact indicator_nonneg (fun _ _ ↦ norm_nonneg _) x
    case hlim =>
      have hphi : Continuous (fun q : ThresholdPhaseSpace ↦
          packetPhaseHomeo (packetOfPhaseParam q) (scale_packetOfPhaseParam_pos q) x) :=
        continuous_packetPhaseHomeo_uncurry.comp (continuous_id.prodMk continuous_const)
      exact ((map_continuous f).comp hphi).tendsto q₀ |>.comp hqs
  exact hvel.prodMk (hpress.prodMk hmu)

/-- Explicit non-constant oscillatory packet sequence
$Q_j = ((\cos j, \sin j, 0),\, 0,\, 1 + \frac{1}{2}\sin j)$ with spatial centers winding on the
unit circle in $\mathbb{R}^3$ and positive scales oscillating in $[1/2, 3/2]$. -/
def ckOscillatingPacket (j : ℕ) : ThresholdPacket where
  center := !₂[Real.cos j, Real.sin j, 0]
  time := 0
  scale := 1 + (1 / 2 : ℝ) * Real.sin j

lemma ckOscillatingPacket_def (j : ℕ) :
    ckOscillatingPacket j = ⟨!₂[Real.cos j, Real.sin j, 0], 0, 1 + (1 / 2 : ℝ) * Real.sin j⟩ :=
  rfl

lemma scale_ckOscillatingPacket_pos (j : ℕ) : 0 < (ckOscillatingPacket j).scale := by
  have hs : -1 ≤ Real.sin (j : ℝ) := Real.neg_one_le_sin j
  dsimp [ckOscillatingPacket]; linarith

/-- Non-constancy of `ckOscillatingPacket`: `ckOscillatingPacket 0 ≠ ckOscillatingPacket 1`. -/
theorem ckOscillatingPacket_zero_ne_one : ckOscillatingPacket 0 ≠ ckOscillatingPacket 1 := by
  intro h
  have hc := congr_arg (fun Q ↦ Q.center 1) h
  simp only [ckOscillatingPacket, Nat.cast_zero, Real.sin_zero, Matrix.cons_val_one,
    Matrix.cons_val_zero, Nat.cast_one] at hc
  exact (Real.sin_pos_of_pos_of_lt_pi zero_lt_one (by linarith [Real.two_le_pi])).ne hc

/-- Normalized decorated state $\mathbf{S}_Q$ attached to a positive-scale packet $Q$ of the smooth
three-dimensional Chandrasekhar–Kendall Navier–Stokes solution `(ckVel ν, ckPress ν)`. -/
def ckPacketDecoratedState (ν p t₀ t₁ : ℝ) (Q : ThresholdPacket) (hr : 0 < Q.scale) :
    DecoratedState :=
  packetDecoratedState Q hr ν p t₀ t₁ (ckVel ν)
    ((isSmoothNavierStokesOn_iff.mp (isSmoothNavierStokesOn_ckVel ν t₀ t₁)).1.of_le (by simp))
    ⟨ckPress ν,
      (isSmoothNavierStokesOn_iff.mp (isSmoothNavierStokesOn_ckVel ν t₀ t₁)).2.1.continuous⟩

lemma ckPacketDecoratedState_def (ν p t₀ t₁ : ℝ) (Q : ThresholdPacket) (hr : 0 < Q.scale) :
    ckPacketDecoratedState ν p t₀ t₁ Q hr =
      packetDecoratedState Q hr ν p t₀ t₁ (ckVel ν)
        ((isSmoothNavierStokesOn_iff.mp (isSmoothNavierStokesOn_ckVel ν t₀ t₁)).1.of_le (by simp))
        ⟨ckPress ν,
          (isSmoothNavierStokesOn_iff.mp (isSmoothNavierStokesOn_ckVel ν t₀ t₁)).2.1.continuous⟩ :=
  rfl

/-- **Stationary Active Markov Renormalization Law on Chandrasekhar–Kendall Packet Sequences**:
for any sequence of packets `Q : ℕ → ThresholdPacket` with centers in `closedBall 0 R`, base times
in `[t_min, t_max]`, and scales in `[r_min, r_max]` (`0 < r_min`), the sequence of normalized
decorated states `ckPacketDecoratedState 1 2 0 1 (Q j)` of the smooth three-dimensional
Chandrasekhar–Kendall Navier–Stokes solution `(ckVel 1, ckPress 1)` lies in a compact chamber
`K : Set DecoratedState`, satisfies a closed exact renormalization transition relation
`T : Set (K × K)`, retains a fixed strictly positive palinstrophy threshold mass `qstar > 0` on one
compact reference chamber `Kstar : Set ThresholdPhaseSpace`, and admits a stationary active Markov
renormalization law `(ρ, P)` on `K`. -/
theorem exists_stationary_markov_law_ckVel_packets
    (Q : ℕ → ThresholdPacket) {R t_min t_max r_min r_max : ℝ} (hr_min : 0 < r_min)
    (hcenter : ∀ j : ℕ, ‖(Q j).center‖ ≤ R)
    (htime : ∀ j : ℕ, (Q j).time ∈ Icc t_min t_max)
    (hscale : ∀ j : ℕ, (Q j).scale ∈ Icc r_min r_max) :
    ∃ (K : Set DecoratedState)
      (hS_mem : ∀ j : ℕ,
        ckPacketDecoratedState 1 2 0 1 (Q j) (lt_of_lt_of_le hr_min (hscale j).1) ∈ K)
      (T : Set (K × K)) (Kstar : Set ThresholdPhaseSpace) (qstar : ℝ)
      (ρ : Measure K) (P : ProbabilityTheory.Kernel K K),
      IsCompact K ∧ IsClosed T ∧ IsCompact Kstar ∧ 0 < qstar ∧
      (∀ p : K × K, p ∈ T → ∃ (lam : ℝ) (hlam : 0 < lam) (a : Vec3) (b : ℝ),
        p.2.1 = transitionDecoratedState lam hlam a b 2 p.1.1) ∧
      (∀ j : ℕ,
        ((⟨ckPacketDecoratedState 1 2 0 1 (Q j) (lt_of_lt_of_le hr_min (hscale j).1),
            hS_mem j⟩ : K),
         (⟨ckPacketDecoratedState 1 2 0 1 (Q (j + 1))
            (lt_of_lt_of_le hr_min (hscale (j + 1)).1), hS_mem (j + 1)⟩ : K)) ∈ T) ∧
      (∀ j : ℕ, ENNReal.ofReal qstar ≤
        (DecoratedState.mu
          (ckPacketDecoratedState 1 2 0 1 (Q j)
            (lt_of_lt_of_le hr_min (hscale j).1))).toMeasure Kstar) ∧
      IsProbabilityMeasure ρ ∧ ProbabilityTheory.IsMarkovKernel P ∧
      ρ.bind P = ρ ∧ (ρ ⊗ₘ P) T = 1 ∧
      ρ { s : K | ENNReal.ofReal qstar ≤ (DecoratedState.mu s.1).toMeasure Kstar } = 1 := by
  let hu2 : ContDiff ℝ 2 (ckVel 1) :=
    (isSmoothNavierStokesOn_iff.mp (isSmoothNavierStokesOn_ckVel 1 0 1)).1.of_le (by simp)
  let πCK : C(Spacetime3, ℝ) := ⟨ckPress 1,
    (isSmoothNavierStokesOn_iff.mp (isSmoothNavierStokesOn_ckVel 1 0 1)).2.1.continuous⟩
  let hr : ∀ j : ℕ, 0 < (Q j).scale := fun j ↦ lt_of_lt_of_le hr_min (hscale j).1
  let S : ℕ → DecoratedState := fun j ↦ ckPacketDecoratedState 1 2 0 1 (Q j) (hr j)
  let Box : Set ThresholdPhaseSpace :=
    Metric.closedBall (0 : Vec3) R ×ˢ
      (Icc t_min t_max ×ˢ (Subtype.val ⁻¹' Icc r_min r_max : Set (Set.Ioi (0 : ℝ))))
  have hIcc_r_compact : IsCompact (Subtype.val ⁻¹' Icc r_min r_max : Set (Set.Ioi (0 : ℝ))) := by
    let emb : Icc r_min r_max → Set.Ioi (0 : ℝ) := fun x ↦ ⟨x.1, lt_of_lt_of_le hr_min x.2.1⟩
    have heq : (Subtype.val ⁻¹' Icc r_min r_max : Set (Set.Ioi (0 : ℝ))) = range emb := by
      ext ⟨r, hr_pos⟩; simp only [mem_preimage, mem_range, emb]
      exact ⟨fun h ↦ ⟨⟨r, h⟩, rfl⟩, fun ⟨⟨_, hx⟩, hxr⟩ ↦ by cases hxr; exact hx⟩
    rw [heq]
    have : CompactSpace (Icc r_min r_max) := isCompact_iff_compactSpace.mp isCompact_Icc
    exact isCompact_range (continuous_subtype_val.subtype_mk _)
  have hBox_compact : IsCompact Box :=
    (isCompact_closedBall 0 R).prod (isCompact_Icc.prod hIcc_r_compact)
  let Φstate : ThresholdPhaseSpace → DecoratedState := fun q ↦
    packetDecoratedState (packetOfPhaseParam q) (scale_packetOfPhaseParam_pos q) 1 2 0 1
      (ckVel 1) hu2 πCK
  have hΦ_cont : Continuous Φstate := continuous_packetDecoratedState_param 1 2 0 1 hu2 πCK
  let K : Set DecoratedState := Φstate '' Box
  have hK_compact : IsCompact K := hBox_compact.image hΦ_cont
  let qSeq : ℕ → ThresholdPhaseSpace := fun j ↦ ((Q j).center, (Q j).time, ⟨(Q j).scale, hr j⟩)
  have hq_mem : ∀ j : ℕ, qSeq j ∈ Box := fun j ↦
    ⟨by simpa [mem_closedBall_zero_iff] using hcenter j, htime j, hscale j⟩
  have hS_eq : ∀ j : ℕ, S j = Φstate (qSeq j) := fun j ↦ rfl
  have hS_mem : ∀ j : ℕ, S j ∈ K := fun j ↦ hS_eq j ▸ ⟨qSeq j, hq_mem j, rfl⟩
  let T_amb : Set (DecoratedState × DecoratedState) :=
    (fun pq : ThresholdPhaseSpace × ThresholdPhaseSpace ↦ (Φstate pq.1, Φstate pq.2)) ''
      (Box ×ˢ Box)
  have hT_amb_closed : IsClosed T_amb :=
    ((hBox_compact.prod hBox_compact).image
      ((hΦ_cont.comp continuous_fst).prodMk (hΦ_cont.comp continuous_snd))).isClosed
  let T : Set (K × K) := { p : K × K | (p.1.1, p.2.1) ∈ T_amb }
  have hT_closed : IsClosed T := hT_amb_closed.preimage
    ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd))
  have hT_renorm : ∀ p : K × K, p ∈ T → ∃ (lam : ℝ) (hlam : 0 < lam) (a : Vec3) (b : ℝ),
      p.2.1 = transitionDecoratedState lam hlam a b 2 p.1.1 := by
    rintro ⟨⟨s₁, hs₁⟩, ⟨s₂, hs₂⟩⟩ ⟨⟨q₁, q₂⟩, -, heq⟩
    rcases Prod.mk.inj heq with ⟨hs₁_eq, hs₂_eq⟩
    refine ⟨transitionScale (packetOfPhaseParam q₁) (packetOfPhaseParam q₂),
      transitionScale_pos (scale_packetOfPhaseParam_pos q₁) (scale_packetOfPhaseParam_pos q₂),
      transitionShift (packetOfPhaseParam q₁) (packetOfPhaseParam q₂),
      transitionTimeShift (packetOfPhaseParam q₁) (packetOfPhaseParam q₂), ?_⟩
    rw [← hs₁_eq, ← hs₂_eq]
    exact packetDecoratedState_transition (scale_packetOfPhaseParam_pos q₁)
      (scale_packetOfPhaseParam_pos q₂) 1 2 0 1 hu2 πCK
  have hT_mem : ∀ j : ℕ, ((⟨S j, hS_mem j⟩ : K), (⟨S (j + 1), hS_mem (j + 1)⟩ : K)) ∈ T :=
    fun j ↦ ⟨(qSeq j, qSeq (j + 1)), ⟨hq_mem j, hq_mem (j + 1)⟩, rfl⟩
  obtain ⟨K₀, q₀, hK₀_compact, hq₀_pos, hK₀_mass⟩ :=
    exists_compact_pos_ambientThresholdMeasure_ckVel
  let Kstar : Set ThresholdPhaseSpace :=
    (fun qx : ThresholdPhaseSpace × ThresholdPhaseSpace ↦
      packetPhaseHomeo (packetOfPhaseParam qx.1) (scale_packetOfPhaseParam_pos qx.1) qx.2)
      '' (Box ×ˢ K₀)
  have hKstar_compact : IsCompact Kstar :=
    (hBox_compact.prod hK₀_compact).image continuous_packetPhaseHomeo_uncurry
  let qstar : ℝ := r_min * q₀
  have hqstar_pos : 0 < qstar := mul_pos hr_min hq₀_pos
  have hmass : ∀ j : ℕ, ENNReal.ofReal qstar ≤ (DecoratedState.mu (S j)).toMeasure Kstar :=
    fun j ↦ by
      change ENNReal.ofReal (r_min * q₀) ≤
        packetThresholdMeasure (Q j) (hr j) 1 2 0 1 (ckVel 1) Kstar
      rw [packetThresholdMeasure_def,
        packetMeasure_apply (Q j) (hr j) 2 _ hKstar_compact.isClosed.measurableSet,
        show (2 : ℝ) * 2 - 3 = 1 by ring, Real.rpow_one, ENNReal.ofReal_mul hr_min.le]
      have hsub : K₀ ⊆ packetPhaseHomeo (Q j) (hr j) ⁻¹' Kstar := fun x hx ↦
        ⟨(qSeq j, x), ⟨hq_mem j, hx⟩, rfl⟩
      exact mul_le_mul' (ENNReal.ofReal_le_ofReal (hscale j).1)
        (hK₀_mass.trans (measure_mono hsub))
  obtain ⟨ρ, P, hρ_prob, hP_markov, hstat, hT1, -, hC1, -, -⟩ :=
    exists_stationary_markov_law_decoratedState S hK_compact hS_mem hT_closed hT_mem
      hKstar_compact hqstar_pos hmass
  exact ⟨K, hS_mem, T, Kstar, qstar, ρ, P, hK_compact, hT_closed, hKstar_compact, hqstar_pos,
    hT_renorm, hT_mem, hmass, hρ_prob, hP_markov, hstat, hT1, hC1⟩

/-- Concrete parameter-free instantiation of `exists_stationary_markov_law_ckVel_packets` on the
non-constant oscillatory packet sequence `ckOscillatingPacket` of the three-dimensional
Chandrasekhar–Kendall Navier–Stokes solution `(ckVel 1, ckPress 1)`. -/
theorem exists_stationary_markov_law_ckVel_oscillating_packets :
    ∃ (K : Set DecoratedState)
      (hS_mem : ∀ j : ℕ,
        ckPacketDecoratedState 1 2 0 1 (ckOscillatingPacket j)
          (scale_ckOscillatingPacket_pos j) ∈ K)
      (T : Set (K × K)) (Kstar : Set ThresholdPhaseSpace) (qstar : ℝ)
      (ρ : Measure K) (P : ProbabilityTheory.Kernel K K),
      IsCompact K ∧ IsClosed T ∧ IsCompact Kstar ∧ 0 < qstar ∧
      (∀ p : K × K, p ∈ T → ∃ (lam : ℝ) (hlam : 0 < lam) (a : Vec3) (b : ℝ),
        p.2.1 = transitionDecoratedState lam hlam a b 2 p.1.1) ∧
      (∀ j : ℕ,
        ((⟨ckPacketDecoratedState 1 2 0 1 (ckOscillatingPacket j)
            (scale_ckOscillatingPacket_pos j), hS_mem j⟩ : K),
         (⟨ckPacketDecoratedState 1 2 0 1 (ckOscillatingPacket (j + 1))
            (scale_ckOscillatingPacket_pos (j + 1)), hS_mem (j + 1)⟩ : K)) ∈ T) ∧
      (∀ j : ℕ, ENNReal.ofReal qstar ≤
        (DecoratedState.mu
          (ckPacketDecoratedState 1 2 0 1 (ckOscillatingPacket j)
            (scale_ckOscillatingPacket_pos j))).toMeasure Kstar) ∧
      IsProbabilityMeasure ρ ∧ ProbabilityTheory.IsMarkovKernel P ∧
      ρ.bind P = ρ ∧ (ρ ⊗ₘ P) T = 1 ∧
      ρ { s : K | ENNReal.ofReal qstar ≤ (DecoratedState.mu s.1).toMeasure Kstar } = 1 := by
  refine exists_stationary_markov_law_ckVel_packets ckOscillatingPacket (R := 1)
    (t_min := 0) (t_max := 0) (r_min := 1 / 2) (r_max := 3 / 2) (by norm_num) (fun j ↦ ?_)
    (fun _ ↦ ⟨le_rfl, le_rfl⟩) (fun j ↦ ?_)
  · have hsq : ‖(ckOscillatingPacket j).center‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp [ckOscillatingPacket, Real.norm_eq_abs, sq_abs, Real.cos_sq_add_sin_sq]
    have hnorm : ‖(ckOscillatingPacket j).center‖ = 1 := by
      rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_one]
    exact hnorm.le
  · dsimp [ckOscillatingPacket]
    exact ⟨by linarith [Real.neg_one_le_sin (j : ℝ)], by linarith [Real.sin_le_one (j : ℝ)]⟩

/-! ### 5. Conditional endpoint compactification alternative -/

private theorem conditional_endpoint_alternative_decoratedState
    (S : ℕ → DecoratedState) (K : Set DecoratedState) (T : Set (K × K))
    (Kstar : Set ThresholdPhaseSpace) {qstar : ℝ} (hqstar : 0 < qstar)
    {a b : ℝ} (η : ℕ → FiniteMeasure (Set.Icc a b)) :
    ¬ (IsCompact K ∧ ∀ j : ℕ, S j ∈ K) ∨
    ¬ (∃ hS : ∀ j : ℕ, S j ∈ K, IsClosed T ∧
        (∀ j : ℕ, ((⟨S j, hS j⟩ : K), (⟨S (j + 1), hS (j + 1)⟩ : K)) ∈ T) ∧
        IsCompact Kstar ∧
        ∀ j : ℕ, ENNReal.ofReal qstar ≤ (DecoratedState.mu (S j)).toMeasure Kstar) ∨
    ((∀ (ηLim : FiniteMeasure (Set.Icc a b)) (sStar : Set.Icc a b) (l r : ℕ → Set.Icc a b),
        Tendsto η atTop (𝓝 ηLim) → Tendsto l atTop (𝓝 sStar) → Tendsto r atTop (𝓝 sStar) →
        (∀ n : ℕ, ENNReal.ofReal qstar ≤ (η n : Measure (Set.Icc a b)) (Set.Icc (l n) (r n))) →
        ENNReal.ofReal qstar ≤ (ηLim : Measure (Set.Icc a b)) {sStar} ∧
          qstar ≤ (ηLim : Measure (Set.Icc a b)).real {sStar} ∧
          0 < (ηLim : Measure (Set.Icc a b)) {sStar}) ∧
      ∃ (ρ : Measure K) (P : ProbabilityTheory.Kernel K K),
        IsProbabilityMeasure ρ ∧ ProbabilityTheory.IsMarkovKernel P ∧
        ρ.bind P = ρ ∧ (ρ ⊗ₘ P) T = 1 ∧ (ρ ⊗ₘ P) Tᶜ = 0 ∧
        ρ { s : K | ENNReal.ofReal qstar ≤ (DecoratedState.mu s.1).toMeasure Kstar } = 1 ∧
        ρ { s : K | qstar ≤ (DecoratedState.mu s.1).toMeasure.real Kstar } = 1 ∧
        ρ { s : K | 0 < (DecoratedState.mu s.1).toMeasure Kstar } = 1) := by
  by_cases h1 : IsCompact K ∧ ∀ j : ℕ, S j ∈ K
  · by_cases h2 : ∃ hS : ∀ j : ℕ, S j ∈ K, IsClosed T ∧
        (∀ j : ℕ, ((⟨S j, hS j⟩ : K), (⟨S (j + 1), hS (j + 1)⟩ : K)) ∈ T) ∧
        IsCompact Kstar ∧
        ∀ j : ℕ, ENNReal.ofReal qstar ≤ (DecoratedState.mu (S j)).toMeasure Kstar
    · rcases h1 with ⟨hK, -⟩
      rcases h2 with ⟨hS, hT_closed, hT_mem, hKstar, hmass⟩
      refine Or.inr (Or.inr ⟨fun ηLim sStar l r hη hl hr hη_mass ↦
        measure_singleton_ge_of_shrinking_closed_intervals hη sStar hl hr hqstar hη_mass,
        exists_stationary_markov_law_decoratedState S hK hS hT_closed hT_mem hKstar hqstar hmass⟩)
    · exact Or.inr (Or.inl h2)
  · exact Or.inl h1

/-- Explicit four-branch endpoint dichotomy splitting the compactified regime into the
shrinking-time temporal atom case and the non-shrinking active stationary Markov renormalization
case, with zero vacuous implication branches. -/
theorem endpoint_four_way_alternative_decoratedState
    (S : ℕ → DecoratedState) (K : Set DecoratedState) (T : Set (K × K))
    (Kstar : Set ThresholdPhaseSpace) {qstar : ℝ} (hqstar : 0 < qstar)
    {a b : ℝ} (η : ℕ → FiniteMeasure (Set.Icc a b)) :
    ¬ (IsCompact K ∧ ∀ j : ℕ, S j ∈ K) ∨
    ¬ (∃ hS : ∀ j : ℕ, S j ∈ K, IsClosed T ∧
        (∀ j : ℕ, ((⟨S j, hS j⟩ : K), (⟨S (j + 1), hS (j + 1)⟩ : K)) ∈ T) ∧
        IsCompact Kstar ∧
        ∀ j : ℕ, ENNReal.ofReal qstar ≤ (DecoratedState.mu (S j)).toMeasure Kstar) ∨
    ((∃ (ηLim : FiniteMeasure (Set.Icc a b)) (sStar : Set.Icc a b),
        Tendsto η atTop (𝓝 ηLim) ∧
        ENNReal.ofReal qstar ≤ (ηLim : Measure (Set.Icc a b)) {sStar} ∧
        qstar ≤ (ηLim : Measure (Set.Icc a b)).real {sStar}) ∧
      ∃ (ρ : Measure K) (P : ProbabilityTheory.Kernel K K),
        IsProbabilityMeasure ρ ∧ ProbabilityTheory.IsMarkovKernel P ∧
        ρ.bind P = ρ ∧ (ρ ⊗ₘ P) T = 1 ∧
        ρ { s : K | ENNReal.ofReal qstar ≤ (DecoratedState.mu s.1).toMeasure Kstar } = 1) ∨
    ((¬ ∃ (ηLim : FiniteMeasure (Set.Icc a b)) (sStar : Set.Icc a b) (l r : ℕ → Set.Icc a b),
        Tendsto η atTop (𝓝 ηLim) ∧ Tendsto l atTop (𝓝 sStar) ∧ Tendsto r atTop (𝓝 sStar) ∧
        ∀ n : ℕ, ENNReal.ofReal qstar ≤ (η n : Measure (Set.Icc a b)) (Set.Icc (l n) (r n))) ∧
      ∃ (ρ : Measure K) (P : ProbabilityTheory.Kernel K K),
        IsProbabilityMeasure ρ ∧ ProbabilityTheory.IsMarkovKernel P ∧
        ρ.bind P = ρ ∧ (ρ ⊗ₘ P) T = 1 ∧
        ρ { s : K | ENNReal.ofReal qstar ≤ (DecoratedState.mu s.1).toMeasure Kstar } = 1) := by
  rcases conditional_endpoint_alternative_decoratedState S K T Kstar hqstar η with
    h1 | h2 | ⟨hatom, hlaw⟩
  · exact Or.inl h1
  · exact Or.inr (Or.inl h2)
  · obtain ⟨ρ, P, hρ, hP, hstat, hT1, -, hC1, -, -⟩ := hlaw
    by_cases hshrink : ∃ (ηLim : FiniteMeasure (Set.Icc a b)) (sStar : Set.Icc a b)
        (l r : ℕ → Set.Icc a b),
        Tendsto η atTop (𝓝 ηLim) ∧ Tendsto l atTop (𝓝 sStar) ∧ Tendsto r atTop (𝓝 sStar) ∧
        ∀ n : ℕ, ENNReal.ofReal qstar ≤ (η n : Measure (Set.Icc a b)) (Set.Icc (l n) (r n))
    · obtain ⟨ηLim, sStar, l, r, hη, hl, hr, hmass⟩ := hshrink
      obtain ⟨hge, hreal, -⟩ := hatom ηLim sStar l r hη hl hr hmass
      exact Or.inr (Or.inr (Or.inl ⟨⟨ηLim, sStar, hη, hge, hreal⟩,
        ⟨ρ, P, hρ, hP, hstat, hT1, hC1⟩⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨hshrink, ⟨ρ, P, hρ, hP, hstat, hT1, hC1⟩⟩))

end Papers.arxiv_2605_01873

end
