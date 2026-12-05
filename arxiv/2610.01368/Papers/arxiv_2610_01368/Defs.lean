module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harris K. Armeniakos, Petros S. Bithas,
   Konstantinos Maliatsos, Christos Masouros, Athanasios G. Kanatas, "Communication and Sensing
   Coverage of UAV Corridor under Beam Misalignment Error", arXiv:2610.01368 (v1),
   https://arxiv.org/abs/2610.01368. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Euclidean.AnnularSector
public import PaperLib.Probability.Distributions.BivariateGaussian.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Distributions.Gamma

/-!
# System Model and Definitions for UAV Corridor JCAS under Beam Misalignment

This module defines the system parameters, cylindrical UAV corridor geometry, 3D 3GPP antenna
radiation pattern, bivariate normal beam misalignment model, probabilistic LoS/NLoS blockage and
path-loss model, Nakagami-$m$ fading and Swerling I RCS distributions, joint probability space,
sensing/communication SIRs, and the joint sensing and communication (JCAS) coverage probability
(Definition 1) from Armeniakos et al. (`arXiv:2610.01368v1`, Sections II and III).

## Main declarations

* `LinkState`: Line-of-sight (`LoS`) or non-line-of-sight (`NLoS`) link state.
* `JCASParams`, `defaultJCASParams`: System parameters and Section IV baseline witness.
* `corridorSet`, `corridorVolume`, `corridorPDF`, `corridorMeasure`: Cylindrical UAV corridor.
* `antennaGainV`, `antennaGainH`, `antennaGain3D`, `antennaFactor3D`, `misalignedAntennaFactor`,
  `misalignedGainAt`: 3D 3GPP radiation pattern and misaligned multiplicative gain.
* `losProb`, `nlosProb`, `linkProb`, `pathLoss`, `nakagamiShape`: Blockage and channel model.
* `misalignmentPDF`, `misalignmentMeasure`, `rcsMeasure`, `fadingMeasure`, `jcasMeasure`:
  Joint probability space for the 3D BPP UAV corridor JCAS network.
* `sensingSIR`, `commSIR`, `jcasCoverageProb`: Sensing/communication SIRs and JCAS CP.
-/

namespace Papers.arxiv_2610_01368

open MeasureTheory ProbabilityTheory

@[expose] public section

/-- Link propagation state between a UAV-UE and the terrestrial base station (`t ∈ {L, N}`). -/
inductive LinkState : Type
  | LoS
  | NLoS
  deriving DecidableEq, Repr

instance : Fintype LinkState where
  elems := {.LoS, .NLoS}
  complete t := by cases t <;> simp

/-- System parameters for the UAV corridor-assisted JCAS network (Section II). -/
structure JCASParams : Type where
  /-- Axial length `L` of the cylindrical UAV corridor (meters). -/
  L : ℝ
  hL : 0 < L
  /-- Cross-sectional radius `R` of the cylindrical UAV corridor (meters). -/
  R : ℝ
  hR : 0 < R
  /-- Center altitude `h` of the UAV corridor above ground (meters), satisfying `R < h`. -/
  h : ℝ
  hh : R < h
  /-- Fixed number `N` of UAV-UEs in the corridor (`N ≥ 2`, giving `N - 1 ≥ 1` interferers). -/
  N : ℕ
  hN : 2 ≤ N
  /-- Vertical `3` dB beamwidth `θ_{3dB}` (radians). -/
  θ_3dB : ℝ
  hθ3 : 0 < θ_3dB
  /-- Horizontal `3` dB beamwidth `φ_{3dB}` (radians). -/
  φ_3dB : ℝ
  hφ3 : 0 < φ_3dB
  /-- Front-to-back side-lobe attenuation `SLA` (in dB, `30` dB in the 3GPP model). -/
  SLA : ℝ
  hSLA : 0 ≤ SLA
  /-- Maximum boresight antenna gain `G_max` (in dBi). -/
  G_max : ℝ
  /-- Scaling constant `c > 0` relating misalignment standard deviations to `3` dB beamwidths. -/
  c : ℝ
  hc : 0 < c
  /-- Correlation coefficient `ρ ∈ (-1, 1)` between elevation and azimuth misalignment errors. -/
  ρ : ℝ
  hρ : |ρ| < 1
  /-- Environment blockage parameter `α > 0`. -/
  α : ℝ
  hα : 0 < α
  /-- Environment blockage slope parameter `b`. -/
  b : ℝ
  /-- Line-of-sight path-loss exponent `α_L > 0`. -/
  α_L : ℝ
  hαL : 0 < α_L
  /-- Non-line-of-sight path-loss exponent `α_N > 0`. -/
  α_N : ℝ
  hαN : 0 < α_N
  /-- Integer Nakagami shape parameter `m_L ≥ 1` for LoS links. -/
  m_L : ℕ
  hmL : 1 ≤ m_L
  /-- Integer Nakagami shape parameter `m_N ≥ 1` for NLoS links. -/
  m_N : ℕ
  hmN : 1 ≤ m_N
  /-- Mean radar cross-section `σ̄ > 0` under the Swerling I exponential model. -/
  σ_bar : ℝ
  hσ : 0 < σ_bar

noncomputable section

/-- Canonical baseline system parameters from Section IV (Suburban environment, `45° = π / 4`). -/
def defaultJCASParams : JCASParams where
  L := 100
  hL := by norm_num
  R := 5
  hR := by norm_num
  h := 100
  hh := by norm_num
  N := 10
  hN := by norm_num
  θ_3dB := Real.pi / 4
  hθ3 := by positivity
  φ_3dB := Real.pi / 4
  hφ3 := by positivity
  SLA := 30
  hSLA := by norm_num
  G_max := 8
  c := 1 / 10
  hc := by norm_num
  ρ := 0
  hρ := by norm_num
  α := 67309 / 10000
  hα := by norm_num
  b := 4434 / 10000
  α_L := 21 / 10
  hαL := by norm_num
  α_N := 4
  hαN := by norm_num
  m_L := 3
  hmL := by norm_num
  m_N := 1
  hmN := by norm_num
  σ_bar := 7 / 10
  hσ := by norm_num

/-- Three-dimensional Cartesian coordinate `(x, y, z)`. -/
abbrev Vec3 : Type := ℝ × ℝ × ℝ

/-- Finite cylindrical UAV corridor `C(L, R)` centered at `(0, 0, h)` with axial extent
`[-L/2, L/2]` and radius `R` (Section II-A, Lemma 1). -/
def corridorSet (L R h : ℝ) : Set Vec3 :=
  {w | w.1 ∈ Set.Icc (-L / 2) (L / 2) ∧ w.2.1 ^ 2 + (w.2.2 - h) ^ 2 ≤ R ^ 2}

theorem corridorSet_def (L R h : ℝ) :
    corridorSet L R h =
      {w | w.1 ∈ Set.Icc (-L / 2) (L / 2) ∧ w.2.1 ^ 2 + (w.2.2 - h) ^ 2 ≤ R ^ 2} :=
  rfl

@[simp, grind =]
theorem mem_corridorSet_iff {L R h : ℝ} {w : Vec3} :
    w ∈ corridorSet L R h ↔
      w.1 ∈ Set.Icc (-L / 2) (L / 2) ∧ w.2.1 ^ 2 + (w.2.2 - h) ^ 2 ≤ R ^ 2 :=
  Iff.rfl

/-- Geometric volume `|C(L, R)| = π R^2 L` of the cylindrical corridor (Lemma 1). -/
def corridorVolume (L R : ℝ) : ℝ :=
  Real.pi * R ^ 2 * L

theorem corridorVolume_def (L R : ℝ) :
    corridorVolume L R = Real.pi * R ^ 2 * L :=
  rfl

/-- Horizontal radial distance `√(x^2 + y^2)` from the terrestrial BS at the origin. -/
def radialDistXY (w : Vec3) : ℝ :=
  Real.sqrt (w.1 ^ 2 + w.2.1 ^ 2)

theorem radialDistXY_def (w : Vec3) :
    radialDistXY w = Real.sqrt (w.1 ^ 2 + w.2.1 ^ 2) :=
  rfl

/-- Three-dimensional Euclidean distance `‖w‖ = √(x^2 + y^2 + z^2)` from the terrestrial BS. -/
def euclidDist3D (w : Vec3) : ℝ :=
  Real.sqrt (w.1 ^ 2 + w.2.1 ^ 2 + w.2.2 ^ 2)

theorem euclidDist3D_def (w : Vec3) :
    euclidDist3D w = Real.sqrt (w.1 ^ 2 + w.2.1 ^ 2 + w.2.2 ^ 2) :=
  rfl

/-- Four-quadrant azimuth angle `φ = atan2(y, x)` (Lemma 2). -/
def azimuthAngle (w : Vec3) : ℝ :=
  Real.arctan2 w.2.1 w.1

theorem azimuthAngle_def (w : Vec3) :
    azimuthAngle w = Real.arctan2 w.2.1 w.1 :=
  rfl

/-- Zenith angle `θ = arctan(√(x^2 + y^2) / z)` (Lemma 2). -/
def zenithAngle (w : Vec3) : ℝ :=
  Real.arctan (radialDistXY w / w.2.2)

theorem zenithAngle_def (w : Vec3) :
    zenithAngle w = Real.arctan (radialDistXY w / w.2.2) :=
  rfl

/-- Elevation angle `arctan(z / √(x^2 + y^2)) · (180 / π)` in degrees (Section II-C). -/
def elevAngleDeg (w : Vec3) : ℝ :=
  Real.arctan (w.2.2 / radialDistXY w) * (180 / Real.pi)

theorem elevAngleDeg_def (w : Vec3) :
    elevAngleDeg w = Real.arctan (w.2.2 / radialDistXY w) * (180 / Real.pi) :=
  rfl

/-- Vertical 3GPP radiation power pattern `G_{3gpp}^V(θ, θ_0)` in dB (Section II-B, eq. (1)). -/
def antennaGainV (θ_3dB SLA θ θ₀ : ℝ) : ℝ :=
  -min (12 * ((θ - θ₀) / θ_3dB) ^ 2) SLA

theorem antennaGainV_def (θ_3dB SLA θ θ₀ : ℝ) :
    antennaGainV θ_3dB SLA θ θ₀ = -min (12 * ((θ - θ₀) / θ_3dB) ^ 2) SLA :=
  rfl

/-- Horizontal 3GPP radiation power pattern `G_{3gpp}^H(φ, φ_0)` in dB (Section II-B, eq. (1)). -/
def antennaGainH (φ_3dB SLA φ φ₀ : ℝ) : ℝ :=
  -min (12 * ((φ - φ₀) / φ_3dB) ^ 2) SLA

theorem antennaGainH_def (φ_3dB SLA φ φ₀ : ℝ) :
    antennaGainH φ_3dB SLA φ φ₀ = -min (12 * ((φ - φ₀) / φ_3dB) ^ 2) SLA :=
  rfl

/-- Combined 3D 3GPP radiation power pattern `G_{3gpp}^{3D}(θ, θ_0, φ, φ_0)` in dB. -/
def antennaGain3D (θ_3dB φ_3dB SLA G_max θ θ₀ φ φ₀ : ℝ) : ℝ :=
  G_max - min (-antennaGainV θ_3dB SLA θ θ₀ - antennaGainH φ_3dB SLA φ φ₀) SLA

theorem antennaGain3D_def (θ_3dB φ_3dB SLA G_max θ θ₀ φ φ₀ : ℝ) :
    antennaGain3D θ_3dB φ_3dB SLA G_max θ θ₀ φ φ₀ =
      G_max - min (-antennaGainV θ_3dB SLA θ θ₀ - antennaGainH φ_3dB SLA φ φ₀) SLA :=
  rfl

/-- Multiplicative linear 3D 3GPP antenna gain factor `g_{3gpp}^{3D}(θ, θ_0, φ, φ_0)`. -/
def antennaFactor3D (θ_3dB φ_3dB SLA G_max θ θ₀ φ φ₀ : ℝ) : ℝ :=
  (10 : ℝ) ^ (antennaGain3D θ_3dB φ_3dB SLA G_max θ θ₀ φ φ₀ / 10)

theorem antennaFactor3D_def (θ_3dB φ_3dB SLA G_max θ θ₀ φ φ₀ : ℝ) :
    antennaFactor3D θ_3dB φ_3dB SLA G_max θ θ₀ φ φ₀ =
      (10 : ℝ) ^ (antennaGain3D θ_3dB φ_3dB SLA G_max θ θ₀ φ φ₀ / 10) :=
  rfl

/-- Misaligned multiplicative antenna gain factor `g_{mis}^ε(θ, θ_0, φ, φ_0)` (eq. (3)). -/
def misalignedAntennaFactor (p : JCASParams) (ε : ℝ × ℝ) (θ θ₀ φ φ₀ : ℝ) : ℝ :=
  antennaFactor3D p.θ_3dB p.φ_3dB p.SLA p.G_max θ (θ₀ + ε.1) φ (φ₀ + ε.2)

theorem misalignedAntennaFactor_def (p : JCASParams) (ε : ℝ × ℝ) (θ θ₀ φ φ₀ : ℝ) :
    misalignedAntennaFactor p ε θ θ₀ φ φ₀ =
      antennaFactor3D p.θ_3dB p.φ_3dB p.SLA p.G_max θ (θ₀ + ε.1) φ (φ₀ + ε.2) :=
  rfl

/-- Misaligned multiplicative antenna gain `g_{mis}^ε(w_i | w_0)` evaluated at UAV positions
`w_i` and `w_0` (Lemma 2). -/
def misalignedGainAt (p : JCASParams) (ε : ℝ × ℝ) (w w₀ : Vec3) : ℝ :=
  misalignedAntennaFactor p ε (zenithAngle w) (zenithAngle w₀) (azimuthAngle w) (azimuthAngle w₀)

theorem misalignedGainAt_def (p : JCASParams) (ε : ℝ × ℝ) (w w₀ : Vec3) :
    misalignedGainAt p ε w w₀ =
      misalignedAntennaFactor p ε
        (zenithAngle w) (zenithAngle w₀) (azimuthAngle w) (azimuthAngle w₀) :=
  rfl

/-- Line-of-sight link probability `P_L(w)` (repaired Al-Hourani modified sigmoid; see
`README.md#formalization-notes`
for the missing `1 +` in Section II-C of `arXiv:2610.01368v1`). -/
def losProb (α b : ℝ) (w : Vec3) : ℝ :=
  1 / (1 + α * Real.exp (-b * (elevAngleDeg w - α)))

theorem losProb_def (α b : ℝ) (w : Vec3) :
    losProb α b w = 1 / (1 + α * Real.exp (-b * (elevAngleDeg w - α))) :=
  rfl

/-- Non-line-of-sight link probability `P_N(w) = 1 - P_L(w)` (Section II-C). -/
def nlosProb (α b : ℝ) (w : Vec3) : ℝ :=
  1 - losProb α b w

theorem nlosProb_def (α b : ℝ) (w : Vec3) :
    nlosProb α b w = 1 - losProb α b w :=
  rfl

/-- Link probability `P_t(w)` for link state `t ∈ {LoS, NLoS}`. -/
def linkProb (α b : ℝ) (t : LinkState) (w : Vec3) : ℝ :=
  match t with
  | .LoS => losProb α b w
  | .NLoS => nlosProb α b w

@[simp, grind =]
theorem linkProb_LoS (α b : ℝ) (w : Vec3) :
    linkProb α b .LoS w = losProb α b w :=
  rfl

@[simp, grind =]
theorem linkProb_NLoS (α b : ℝ) (w : Vec3) :
    linkProb α b .NLoS w = nlosProb α b w :=
  rfl

/-- State-conditioned path loss `l_t(w) = ‖w‖^{-α_t}` (Section II-C, eq. (2)). -/
def pathLoss (p : JCASParams) (t : LinkState) (w : Vec3) : ℝ :=
  match t with
  | .LoS => euclidDist3D w ^ (-p.α_L)
  | .NLoS => euclidDist3D w ^ (-p.α_N)

@[simp, grind =]
theorem pathLoss_LoS (p : JCASParams) (w : Vec3) :
    pathLoss p .LoS w = euclidDist3D w ^ (-p.α_L) :=
  rfl

@[simp, grind =]
theorem pathLoss_NLoS (p : JCASParams) (w : Vec3) :
    pathLoss p .NLoS w = euclidDist3D w ^ (-p.α_N) :=
  rfl

/-- Nakagami integer shape parameter `m_t` for link state `t ∈ {LoS, NLoS}`. -/
def nakagamiShape (p : JCASParams) (t : LinkState) : ℕ :=
  match t with
  | .LoS => p.m_L
  | .NLoS => p.m_N

@[simp, grind =]
theorem nakagamiShape_LoS (p : JCASParams) :
    nakagamiShape p .LoS = p.m_L :=
  rfl

@[simp, grind =]
theorem nakagamiShape_NLoS (p : JCASParams) :
    nakagamiShape p .NLoS = p.m_N :=
  rfl

/-- Joint spatial probability density `f_{w_i}(x, y, z) = 1 / |C(L, R)|` on the corridor
(Lemma 1). -/
def corridorPDF (L R h : ℝ) (w : Vec3) : ℝ :=
  (corridorSet L R h).indicator (fun _ ↦ (corridorVolume L R)⁻¹) w

theorem corridorPDF_def (L R h : ℝ) (w : Vec3) :
    corridorPDF L R h w = (corridorSet L R h).indicator (fun _ ↦ (corridorVolume L R)⁻¹) w :=
  rfl

/-- Uniform probability measure on the cylindrical corridor `C(L, R, h)` (Section II-A). -/
def corridorMeasure (L R h : ℝ) : Measure Vec3 :=
  ENNReal.ofReal (corridorVolume L R)⁻¹ • volume.restrict (corridorSet L R h)

theorem corridorMeasure_def (L R h : ℝ) :
    corridorMeasure L R h =
      ENNReal.ofReal (corridorVolume L R)⁻¹ • volume.restrict (corridorSet L R h) :=
  rfl

/-- Elevation misalignment standard deviation `σ_θ = c · θ_{3dB}` (Section II-B). -/
def misalignmentSigmaθ (p : JCASParams) : ℝ :=
  p.c * p.θ_3dB

theorem misalignmentSigmaθ_def (p : JCASParams) :
    misalignmentSigmaθ p = p.c * p.θ_3dB :=
  rfl

/-- Azimuth misalignment standard deviation `σ_φ = c · φ_{3dB}` (Section II-B). -/
def misalignmentSigmaφ (p : JCASParams) : ℝ :=
  p.c * p.φ_3dB

theorem misalignmentSigmaφ_def (p : JCASParams) :
    misalignmentSigmaφ p = p.c * p.φ_3dB :=
  rfl

/-- Joint bivariate Gaussian PDF `f_ε(θ_{mis}, φ_{mis})` of the 3D beam misalignment error
`ε ~ N(0, Σ_{mis})` (Section II-B, Theorem 1). -/
def misalignmentPDF (p : JCASParams) (ε : ℝ × ℝ) : ℝ :=
  (misalignmentSigmaθ p * misalignmentSigmaφ p)⁻¹ *
    bivariateStdGaussianPDF (ε.1 / misalignmentSigmaθ p) (ε.2 / misalignmentSigmaφ p) p.ρ

theorem misalignmentPDF_def (p : JCASParams) (ε : ℝ × ℝ) :
    misalignmentPDF p ε =
      (misalignmentSigmaθ p * misalignmentSigmaφ p)⁻¹ *
        bivariateStdGaussianPDF (ε.1 / misalignmentSigmaθ p) (ε.2 / misalignmentSigmaφ p) p.ρ :=
  rfl

/-- Bivariate normal distribution `N(0, Σ_{mis})` of the 3D beam misalignment error `ε`. -/
def misalignmentMeasure (p : JCASParams) : Measure (ℝ × ℝ) :=
  (bivariateStdNormal p.ρ).map fun z => (misalignmentSigmaθ p * z.1, misalignmentSigmaφ p * z.2)

theorem misalignmentMeasure_def (p : JCASParams) :
    misalignmentMeasure p =
      (bivariateStdNormal p.ρ).map
        fun z => (misalignmentSigmaθ p * z.1, misalignmentSigmaφ p * z.2) :=
  rfl

/-- Uniform probability measure on `[0, 1]` used for Bernoulli LoS/NLoS state marks. -/
def unitIntervalMeasure : Measure ℝ :=
  volume.restrict (Set.Icc (0 : ℝ) 1)

theorem unitIntervalMeasure_def :
    unitIntervalMeasure = volume.restrict (Set.Icc (0 : ℝ) 1) :=
  rfl

/-- Swerling I exponential radar cross-section distribution `Exp(1 / σ̄)` (Section II-D). -/
def rcsMeasure (p : JCASParams) : Measure ℝ :=
  expMeasure p.σ_bar⁻¹

theorem rcsMeasure_def (p : JCASParams) :
    rcsMeasure p = expMeasure p.σ_bar⁻¹ :=
  rfl

/-- Small-scale Nakagami-`m_t` power-gain distribution `Gamma(m_t, 1 / m_t)` (shape `m_t`, rate
`m_t`, Section II-C). -/
def fadingMeasure (p : JCASParams) (t : LinkState) : Measure ℝ :=
  gammaMeasure (nakagamiShape p t : ℝ) (nakagamiShape p t : ℝ)

theorem fadingMeasure_def (p : JCASParams) (t : LinkState) :
    fadingMeasure p t = gammaMeasure (nakagamiShape p t : ℝ) (nakagamiShape p t : ℝ) :=
  rfl

/-- Independent pair `(h_{i,L}, h_{i,N})` of LoS and NLoS small-scale fading power gains. -/
def fadingPairMeasure (p : JCASParams) : Measure (ℝ × ℝ) :=
  (fadingMeasure p .LoS).prod (fadingMeasure p .NLoS)

theorem fadingPairMeasure_def (p : JCASParams) :
    fadingPairMeasure p = (fadingMeasure p .LoS).prod (fadingMeasure p .NLoS) :=
  rfl

/-- Sample tuple `(w_i, U_i, (h_{i,L}^s, h_{i,N}^s), σ_i)` of one sensing clutter interferer. -/
abbrev SensingInterferer : Type :=
  Vec3 × ℝ × (ℝ × ℝ) × ℝ

/-- Probability law of a single sensing clutter interferer in `Φ^!`. -/
def sensingInterfererMeasure (p : JCASParams) : Measure SensingInterferer :=
  (corridorMeasure p.L p.R p.h).prod
    (unitIntervalMeasure.prod ((fadingPairMeasure p).prod (rcsMeasure p)))

theorem sensingInterfererMeasure_def (p : JCASParams) :
    sensingInterfererMeasure p =
      (corridorMeasure p.L p.R p.h).prod
        (unitIntervalMeasure.prod ((fadingPairMeasure p).prod (rcsMeasure p))) :=
  rfl

/-- Sample tuple `(w_i, U_i, (h_{i,L}^c, h_{i,N}^c))` of one uplink communication interferer. -/
abbrev CommInterferer : Type :=
  Vec3 × ℝ × (ℝ × ℝ)

/-- Probability law of a single communication interferer in `Φ^{!!}` (Footnote 2). -/
def commInterfererMeasure (p : JCASParams) : Measure CommInterferer :=
  (corridorMeasure p.L p.R p.h).prod (unitIntervalMeasure.prod (fadingPairMeasure p))

theorem commInterfererMeasure_def (p : JCASParams) :
    commInterfererMeasure p =
      (corridorMeasure p.L p.R p.h).prod (unitIntervalMeasure.prod (fadingPairMeasure p)) :=
  rfl

/-- Joint sample space `(w_0, ε, U_0, h_0^s, h_0^c, σ_0, Φ^!, Φ^{!!})` of the JCAS network. -/
abbrev JCASOutcome (N : ℕ) : Type :=
  Vec3 × (ℝ × ℝ) × ℝ × (ℝ × ℝ) × (ℝ × ℝ) × ℝ ×
    (Fin (N - 1) → SensingInterferer) × (Fin (N - 1) → CommInterferer)

/-- Joint probability measure of the UAV corridor-assisted JCAS network (Section II). -/
def jcasMeasure (p : JCASParams) : Measure (JCASOutcome p.N) :=
  (corridorMeasure p.L p.R p.h).prod
    ((misalignmentMeasure p).prod
      (unitIntervalMeasure.prod
        ((fadingPairMeasure p).prod
          ((fadingPairMeasure p).prod
            ((rcsMeasure p).prod
              ((Measure.pi fun _ : Fin (p.N - 1) => sensingInterfererMeasure p).prod
                (Measure.pi fun _ : Fin (p.N - 1) => commInterfererMeasure p)))))))

theorem jcasMeasure_def (p : JCASParams) :
    jcasMeasure p =
      (corridorMeasure p.L p.R p.h).prod
        ((misalignmentMeasure p).prod
          (unitIntervalMeasure.prod
            ((fadingPairMeasure p).prod
              ((fadingPairMeasure p).prod
                ((rcsMeasure p).prod
                  ((Measure.pi fun _ : Fin (p.N - 1) => sensingInterfererMeasure p).prod
                    (Measure.pi fun _ : Fin (p.N - 1) => commInterfererMeasure p))))))) :=
  rfl

/-- Realized link state `t ∈ {LoS, NLoS}` determined by a uniform `[0, 1]` mark `u`. -/
def stateOfMark (α b : ℝ) (w : Vec3) (u : ℝ) : LinkState :=
  if u ≤ losProb α b w then .LoS else .NLoS

theorem stateOfMark_def (α b : ℝ) (w : Vec3) (u : ℝ) :
    stateOfMark α b w u = if u ≤ losProb α b w then .LoS else .NLoS :=
  rfl

/-- Selects the fading power gain corresponding to link state `t`. -/
def selectFading (t : LinkState) (hPair : ℝ × ℝ) : ℝ :=
  match t with
  | .LoS => hPair.1
  | .NLoS => hPair.2

@[simp, grind =]
theorem selectFading_LoS (hPair : ℝ × ℝ) :
    selectFading .LoS hPair = hPair.1 :=
  rfl

@[simp, grind =]
theorem selectFading_NLoS (hPair : ℝ × ℝ) :
    selectFading .NLoS hPair = hPair.2 :=
  rfl

/-- Clutter interference power contributed by a single sensing interferer `ξ ∈ Φ^!` (eq. (3)). -/
def sensingClutterTerm (p : JCASParams) (w₀ : Vec3) (ε : ℝ × ℝ) (ξ : SensingInterferer) : ℝ :=
  let t := stateOfMark p.α p.b ξ.1 ξ.2.1
  misalignedGainAt p ε ξ.1 w₀ ^ 2 * selectFading t ξ.2.2.1 * ξ.2.2.2 * pathLoss p t ξ.1 ^ 2

theorem sensingClutterTerm_def (p : JCASParams) (w₀ : Vec3) (ε : ℝ × ℝ) (ξ : SensingInterferer) :
    sensingClutterTerm p w₀ ε ξ =
      let t := stateOfMark p.α p.b ξ.1 ξ.2.1
      misalignedGainAt p ε ξ.1 w₀ ^ 2 * selectFading t ξ.2.2.1 * ξ.2.2.2 * pathLoss p t ξ.1 ^ 2 :=
  rfl

/-- Aggregate sensing clutter interference `I_s` from the `N - 1` non-tracked UAV-UEs (eq. (3)). -/
def sensingInterference (p : JCASParams) (ω : JCASOutcome p.N) : ℝ :=
  ∑ i : Fin (p.N - 1), sensingClutterTerm p ω.1 ω.2.1 (ω.2.2.2.2.2.2.1 i)

theorem sensingInterference_def (p : JCASParams) (ω : JCASOutcome p.N) :
    sensingInterference p ω =
      ∑ i : Fin (p.N - 1), sensingClutterTerm p ω.1 ω.2.1 (ω.2.2.2.2.2.2.1 i) :=
  rfl

/-- Received sensing echo power `P_{echo}` reflected by the tracked UAV-UE (eq. (3)). -/
def sensingEchoPower (p : JCASParams) (ω : JCASOutcome p.N) : ℝ :=
  let t₀ := stateOfMark p.α p.b ω.1 ω.2.2.1
  misalignedGainAt p ω.2.1 ω.1 ω.1 ^ 2 * selectFading t₀ ω.2.2.2.1 *
    ω.2.2.2.2.2.1 * pathLoss p t₀ ω.1 ^ 2

theorem sensingEchoPower_def (p : JCASParams) (ω : JCASOutcome p.N) :
    sensingEchoPower p ω =
      let t₀ := stateOfMark p.α p.b ω.1 ω.2.2.1
      misalignedGainAt p ω.2.1 ω.1 ω.1 ^ 2 * selectFading t₀ ω.2.2.2.1 *
        ω.2.2.2.2.2.1 * pathLoss p t₀ ω.1 ^ 2 :=
  rfl

/-- Sensing signal-to-interference ratio `SIR_s = P_{echo} / I_s` (Section II-D, eq. (3)). -/
def sensingSIR (p : JCASParams) (ω : JCASOutcome p.N) : ℝ :=
  sensingEchoPower p ω / sensingInterference p ω

theorem sensingSIR_def (p : JCASParams) (ω : JCASOutcome p.N) :
    sensingSIR p ω = sensingEchoPower p ω / sensingInterference p ω :=
  rfl

/-- Uplink interference power contributed by a single interferer `ξ ∈ Φ^{!!}` (eq. (4)). -/
def commInterfTerm (p : JCASParams) (w₀ : Vec3) (ε : ℝ × ℝ) (ξ : CommInterferer) : ℝ :=
  let t := stateOfMark p.α p.b ξ.1 ξ.2.1
  misalignedGainAt p ε ξ.1 w₀ * selectFading t ξ.2.2 * pathLoss p t ξ.1

theorem commInterfTerm_def (p : JCASParams) (w₀ : Vec3) (ε : ℝ × ℝ) (ξ : CommInterferer) :
    commInterfTerm p w₀ ε ξ =
      let t := stateOfMark p.α p.b ξ.1 ξ.2.1
      misalignedGainAt p ε ξ.1 w₀ * selectFading t ξ.2.2 * pathLoss p t ξ.1 :=
  rfl

/-- Aggregate uplink communication interference `I_c` from the `N - 1` interferers (eq. (4)). -/
def commInterference (p : JCASParams) (ω : JCASOutcome p.N) : ℝ :=
  ∑ i : Fin (p.N - 1), commInterfTerm p ω.1 ω.2.1 (ω.2.2.2.2.2.2.2 i)

theorem commInterference_def (p : JCASParams) (ω : JCASOutcome p.N) :
    commInterference p ω =
      ∑ i : Fin (p.N - 1), commInterfTerm p ω.1 ω.2.1 (ω.2.2.2.2.2.2.2 i) :=
  rfl

/-- Desired uplink communication signal power `S_0` from the tracked UAV-UE (eq. (4)). -/
def commSignalPower (p : JCASParams) (ω : JCASOutcome p.N) : ℝ :=
  let t₀ := stateOfMark p.α p.b ω.1 ω.2.2.1
  misalignedGainAt p ω.2.1 ω.1 ω.1 * selectFading t₀ ω.2.2.2.2.1 * pathLoss p t₀ ω.1

theorem commSignalPower_def (p : JCASParams) (ω : JCASOutcome p.N) :
    commSignalPower p ω =
      let t₀ := stateOfMark p.α p.b ω.1 ω.2.2.1
      misalignedGainAt p ω.2.1 ω.1 ω.1 * selectFading t₀ ω.2.2.2.2.1 * pathLoss p t₀ ω.1 :=
  rfl

/-- Communication signal-to-interference ratio `SIR_c = S_0 / I_c` (Section II-D, eq. (4)). -/
def commSIR (p : JCASParams) (ω : JCASOutcome p.N) : ℝ :=
  commSignalPower p ω / commInterference p ω

theorem commSIR_def (p : JCASParams) (ω : JCASOutcome p.N) :
    commSIR p ω = commSignalPower p ω / commInterference p ω :=
  rfl

/-- Definition 1: Joint sensing and communication (JCAS) coverage probability
`P_{cs}(θ_c, θ_s) ≜ P[SIR_c > θ_c, SIR_s > θ_s]` (Section III, eq. (5)). -/
def jcasCoverageProb (p : JCASParams) (θ_c θ_s : ℝ) : ℝ :=
  (jcasMeasure p).real {ω | commSIR p ω > θ_c ∧ sensingSIR p ω > θ_s}

theorem jcasCoverageProb_def (p : JCASParams) (θ_c θ_s : ℝ) :
    jcasCoverageProb p θ_c θ_s =
      (jcasMeasure p).real {ω | commSIR p ω > θ_c ∧ sensingSIR p ω > θ_s} :=
  rfl

end

end

end Papers.arxiv_2610_01368
