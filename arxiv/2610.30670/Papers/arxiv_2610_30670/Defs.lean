module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingze Ding, Zijian Zhou, Bingli Jiao, Rui
   Zhang, "Two-Timescale Antenna Positioning for Pinching-Antenna System Based on Statistical
   Channel Information", arXiv:2610.30670 (v1), https://arxiv.org/abs/2610.30670, DOI:
   https://doi.org/10.1109/TCOMM.2026.3745140. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# System, Channel, and Signal Definitions for Two-Timescale PASS

Defines the geometry, statistical and instantaneous Rician channel models, transmit signal model,
SINR, achievable rates, and non-degenerate domain witnesses for pinching-antenna systems (PASS)
on canonical Euclidean and complex matrix carriers.

## Main declarations

- `PassGeometry`, `PassGeometry.IsValid`: waveguide layout, user locations in
  `EuclideanSpace ℝ (Fin 3)`, and small-timescale movement lengths.
- `ChannelParams`, `ChannelParams.IsValid`, `ChannelParams.waveguideWavelength`: carrier
  wavelength, refractive index, path-loss parameters, power scaling, and Rician factors.
- `PathRealization`, `IsLoSConsistent`, `RicianChannelLaw`: multi-path AoD and path-response
  realizations, deterministic LoS path consistency, and statistical Rician distribution.
- `largeRegion`, `smallRegion`, `centeredRegion`, `paPos`, `distToUser`: PA positioning intervals
  and 3D Euclidean coordinates.
- `waveguideResp`, `phaseVec`, `stackedPhaseVec`, `pathResponseMatrix`, `userChannel`,
  `channelMatrix`, `statChannelVec`, `statChannelMatrix`: in-waveguide and free-space PASS
  channels.
- `frobeniusNormSq`, `sinr`, `achievableRate`, `minAchievableRate`: power constraint, receive SINR,
  and per-user/max-min rate metrics.

## Source correspondence

Corresponds to `PASS_two_timescale.tex` (`arXiv:2610.30670v1`),
Section II (`\label{2}`), Eqs. (1)--(12d).

## Formalization notes

None in definitions; notice that when `L_{k,n} = 1` (one-path pure LoS), Section II Eqs.
(8c)--(8d) divide NLoS variance by `L_{k,n} - 1`, whereas Section III-A-1 treats `L_n = 1` as
pure LoS with zero NLoS paths (`RicianChannelLaw` requires NLoS laws only for `1 ≤ l.val`, which
is vacuous when `L_{k,n} = 1`).
-/

public section

noncomputable section

namespace Papers.arxiv_2610_30670

open Real Complex MeasureTheory ProbabilityTheory Matrix

/-! ### 1. Geometry and Positioning Regions -/

/-- Geometric configuration of a multi-waveguide PASS serving `K` single-antenna users over
a rectangular area of size `sx × sy` at waveguide height `height`. -/
@[ext]
structure PassGeometry (N K : ℕ) where
  /-- Length `S_x` of the service area along the waveguide (`x`-axis). -/
  sx : ℝ
  /-- Width `S_y` of the service area along the `y`-axis. -/
  sy : ℝ
  /-- Common height `h` of all waveguides and pinching antennas. -/
  height : ℝ
  /-- Feed-point `y`-coordinates `y_n` of the `N` waveguides. -/
  yCoord : Fin N → ℝ
  /-- Lengths `D_n` of the small-timescale movement regions. -/
  smallLength : Fin N → ℝ
  /-- Three-dimensional user locations `u_k = [X_k, Y_k, Z_k]^T`. -/
  userPos : Fin K → EuclideanSpace ℝ (Fin 3)

/-- Geometric feasibility assumptions: positive area length, valid waveguide `y`-coordinates,
small-scale region lengths within `[0, S_x]`, and users inside `[0, S_x] × [0, S_y]`. -/
def PassGeometry.IsValid {N K : ℕ} (g : PassGeometry N K) : Prop :=
  0 < g.sx ∧ 0 ≤ g.sy ∧
    (∀ n, 0 ≤ g.yCoord n ∧ g.yCoord n ≤ g.sy) ∧
    (∀ n, 0 ≤ g.smallLength n ∧ g.smallLength n ≤ g.sx) ∧
    (∀ k, 0 ≤ g.userPos k 0 ∧ g.userPos k 0 ≤ g.sx ∧
      0 ≤ g.userPos k 1 ∧ g.userPos k 1 ≤ g.sy)

theorem PassGeometry.isValid_def {N K : ℕ} (g : PassGeometry N K) :
    g.IsValid = (0 < g.sx ∧ 0 ≤ g.sy ∧
      (∀ n, 0 ≤ g.yCoord n ∧ g.yCoord n ≤ g.sy) ∧
      (∀ n, 0 ≤ g.smallLength n ∧ g.smallLength n ≤ g.sx) ∧
      (∀ k, 0 ≤ g.userPos k 0 ∧ g.userPos k 0 ≤ g.sx ∧
        0 ≤ g.userPos k 1 ∧ g.userPos k 1 ≤ g.sy)) := by
  rw [PassGeometry.IsValid]

/-- Large-timescale positioning region `X_n^∘ = [D_n / 2, S_x - D_n / 2]` for PA `n`. -/
def largeRegion {N K : ℕ} (g : PassGeometry N K) (n : Fin N) : Set ℝ :=
  Set.Icc (g.smallLength n / 2) (g.sx - g.smallLength n / 2)

@[simp]
theorem mem_largeRegion_iff {N K : ℕ} (g : PassGeometry N K) (n : Fin N) (t : ℝ) :
    t ∈ largeRegion g n ↔ g.smallLength n / 2 ≤ t ∧ t ≤ g.sx - g.smallLength n / 2 := by
  rw [largeRegion]; rfl

/-- Small-timescale movement region `X_n = [x_n^∘ - D_n / 2, x_n^∘ + D_n / 2]` around `x₀ n`. -/
def smallRegion {N K : ℕ} (g : PassGeometry N K) (x₀ : Fin N → ℝ) (n : Fin N) : Set ℝ :=
  Set.Icc (x₀ n - g.smallLength n / 2) (x₀ n + g.smallLength n / 2)

@[simp]
theorem mem_smallRegion_iff {N K : ℕ} (g : PassGeometry N K) (x₀ : Fin N → ℝ) (n : Fin N)
    (t : ℝ) :
    t ∈ smallRegion g x₀ n ↔ x₀ n - g.smallLength n / 2 ≤ t ∧ t ≤ x₀ n + g.smallLength n / 2 := by
  rw [smallRegion]; rfl

/-- Centered small-scale displacement interval `[-D_n / 2, D_n / 2]`. -/
def centeredRegion {N K : ℕ} (g : PassGeometry N K) (n : Fin N) : Set ℝ :=
  Set.Icc (-(g.smallLength n / 2)) (g.smallLength n / 2)

@[simp]
theorem mem_centeredRegion_iff {N K : ℕ} (g : PassGeometry N K) (n : Fin N) (t : ℝ) :
    t ∈ centeredRegion g n ↔ -(g.smallLength n / 2) ≤ t ∧ t ≤ g.smallLength n / 2 := by
  rw [centeredRegion]; rfl

/-- Centered displacement `x_n - x_n^∘` lies in `centeredRegion` iff `x_n ∈ smallRegion`. -/
theorem sub_mem_centeredRegion_iff {N K : ℕ} (g : PassGeometry N K) (x₀ : Fin N → ℝ) (n : Fin N)
    (t : ℝ) :
    t - x₀ n ∈ centeredRegion g n ↔ t ∈ smallRegion g x₀ n := by
  simp only [mem_centeredRegion_iff, mem_smallRegion_iff]
  constructor <;> intro h <;> constructor <;> linarith

/-- Every point of `smallRegion g x₀ n` remains inside the waveguide `[0, S_x]` whenever
`x₀ n ∈ largeRegion g n`. -/
theorem smallRegion_subset_waveguide {N K : ℕ} (g : PassGeometry N K) {x₀ : Fin N → ℝ} {n : Fin N}
    (hx₀ : x₀ n ∈ largeRegion g n) :
    smallRegion g x₀ n ⊆ Set.Icc 0 g.sx := by
  intro t ht
  rw [mem_largeRegion_iff] at hx₀
  rw [mem_smallRegion_iff] at ht
  exact ⟨by linarith, by linarith⟩

/-- A valid geometry guarantees `largeRegion g n` is nonempty. -/
theorem largeRegion_nonempty {N K : ℕ} {g : PassGeometry N K} (hg : g.IsValid) (n : Fin N) :
    (largeRegion g n).Nonempty := by
  rw [PassGeometry.isValid_def] at hg
  refine ⟨g.smallLength n / 2, ?_⟩
  have hn := hg.2.2.2.1 n
  rw [mem_largeRegion_iff]
  exact ⟨le_rfl, by linarith⟩

/-- 3D Cartesian coordinate `p_n = [x_n, y_n, h]^T` of pinching antenna `n`. -/
def paPos {N : ℕ} (y : Fin N → ℝ) (h : ℝ) (x : Fin N → ℝ) (n : Fin N) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![x n, y n, h]

theorem paPos_def {N : ℕ} (y : Fin N → ℝ) (h : ℝ) (x : Fin N → ℝ) (n : Fin N) :
    paPos y h x n = WithLp.toLp 2 ![x n, y n, h] := by
  rw [paPos]

@[simp]
theorem paPos_apply_zero {N : ℕ} (y : Fin N → ℝ) (h : ℝ) (x : Fin N → ℝ) (n : Fin N) :
    paPos y h x n 0 = x n := by
  rw [paPos_def]; rfl

@[simp]
theorem paPos_apply_one {N : ℕ} (y : Fin N → ℝ) (h : ℝ) (x : Fin N → ℝ) (n : Fin N) :
    paPos y h x n 1 = y n := by
  rw [paPos_def]; rfl

@[simp]
theorem paPos_apply_two {N : ℕ} (y : Fin N → ℝ) (h : ℝ) (x : Fin N → ℝ) (n : Fin N) :
    paPos y h x n 2 = h := by
  rw [paPos_def]; rfl

/-- Euclidean distance `d_{k,n} = ‖p_n^∘ - u_k‖₂` between large-timescale PA `n` and user `k`. -/
def distToUser {N K : ℕ} (g : PassGeometry N K) (x₀ : Fin N → ℝ) (k : Fin K) (n : Fin N) : ℝ :=
  ‖paPos g.yCoord g.height x₀ n - g.userPos k‖

theorem distToUser_def {N K : ℕ} (g : PassGeometry N K) (x₀ : Fin N → ℝ) (k : Fin K)
    (n : Fin N) :
    distToUser g x₀ k n = ‖paPos g.yCoord g.height x₀ n - g.userPos k‖ := by
  rw [distToUser]

theorem distToUser_sq {N K : ℕ} (g : PassGeometry N K) (x₀ : Fin N → ℝ) (k : Fin K) (n : Fin N) :
    distToUser g x₀ k n ^ 2 =
      (x₀ n - g.userPos k 0) ^ 2 + (g.yCoord n - g.userPos k 1) ^ 2 +
        (g.height - g.userPos k 2) ^ 2 := by
  rw [distToUser_def, EuclideanSpace.norm_sq_eq]
  simp only [Fin.sum_univ_three, PiLp.sub_apply, Real.norm_eq_abs, sq_abs,
    paPos_apply_zero, paPos_apply_one, paPos_apply_two]

theorem distToUser_nonneg {N K : ℕ} (g : PassGeometry N K) (x₀ : Fin N → ℝ) (k : Fin K)
    (n : Fin N) : 0 ≤ distToUser g x₀ k n := by
  rw [distToUser_def]; exact norm_nonneg _

/-! ### 2. Channel Parameters and Multi-Path Realizations -/

/-- Electromagnetic and large-scale fading parameters of the PASS channel. -/
@[ext]
structure ChannelParams (N K : ℕ) where
  /-- Free-space carrier wavelength `λ`. -/
  wavelength : ℝ
  /-- Effective refractive index `n_e` of the dielectric waveguides. -/
  waveIndex : ℝ
  /-- Reference channel gain `β_0` at 1 m. -/
  refGain : ℝ
  /-- Path-loss exponent `α`. -/
  pathLossExp : ℝ
  /-- Per-PA power-scaling factors `ρ_n`. -/
  powerScale : Fin N → ℝ
  /-- Rician factors `κ_{k,n}` between PA `n` and user `k`. -/
  ricianFactor : Fin K → Fin N → ℝ
  /-- Number of propagation paths `L_{k,n}` between PA `n` and user `k`. -/
  numPaths : Fin K → Fin N → ℕ

/-- Waveguide wavelength `λ_W = λ / n_e`. -/
def ChannelParams.waveguideWavelength {N K : ℕ} (p : ChannelParams N K) : ℝ :=
  p.wavelength / p.waveIndex

theorem ChannelParams.waveguideWavelength_def {N K : ℕ} (p : ChannelParams N K) :
    p.waveguideWavelength = p.wavelength / p.waveIndex := by
  rw [ChannelParams.waveguideWavelength]

/-- Validity predicate for channel parameters. -/
def ChannelParams.IsValid {N K : ℕ} (p : ChannelParams N K) : Prop :=
  0 < p.wavelength ∧ 0 < p.waveIndex ∧ 0 < p.refGain ∧ 0 < p.pathLossExp ∧
    (∀ n, 0 < p.powerScale n) ∧ (∀ k n, 0 ≤ p.ricianFactor k n) ∧
    (∀ k n, 1 ≤ p.numPaths k n)

theorem ChannelParams.isValid_def {N K : ℕ} (p : ChannelParams N K) :
    p.IsValid = (0 < p.wavelength ∧ 0 < p.waveIndex ∧ 0 < p.refGain ∧ 0 < p.pathLossExp ∧
      (∀ n, 0 < p.powerScale n) ∧ (∀ k n, 0 ≤ p.ricianFactor k n) ∧
      (∀ k n, 1 ≤ p.numPaths k n)) := by
  rw [ChannelParams.IsValid]

theorem ChannelParams.waveguideWavelength_pos {N K : ℕ} {p : ChannelParams N K}
    (hp : p.IsValid) : 0 < p.waveguideWavelength := by
  rw [ChannelParams.isValid_def] at hp
  rw [ChannelParams.waveguideWavelength_def]
  exact div_pos hp.1 hp.2.1

/-- Deterministic LoS angle of departure `θ_{k,n}^1 = arccos ((X_k - x_n^∘) / d_{k,n})`. -/
def losAoD {N K : ℕ} (g : PassGeometry N K) (x₀ : Fin N → ℝ) (k : Fin K) (n : Fin N) : ℝ :=
  Real.arccos ((g.userPos k 0 - x₀ n) / distToUser g x₀ k n)

theorem losAoD_def {N K : ℕ} (g : PassGeometry N K) (x₀ : Fin N → ℝ) (k : Fin K) (n : Fin N) :
    losAoD g x₀ k n = Real.arccos ((g.userPos k 0 - x₀ n) / distToUser g x₀ k n) := by
  rw [losAoD]

/-- Deterministic LoS path response `b_{k,n}^1`. -/
def losPathResp {N K : ℕ} (g : PassGeometry N K) (p : ChannelParams N K) (x₀ : Fin N → ℝ)
    (k : Fin K) (n : Fin N) : ℂ :=
  ((Real.sqrt (p.refGain * distToUser g x₀ k n ^ (-p.pathLossExp) *
      p.ricianFactor k n / (p.ricianFactor k n + 1)) : ℝ) : ℂ) *
    Complex.exp (Complex.I * ((2 * Real.pi / p.wavelength * distToUser g x₀ k n : ℝ) : ℂ))

theorem losPathResp_def {N K : ℕ} (g : PassGeometry N K) (p : ChannelParams N K)
    (x₀ : Fin N → ℝ) (k : Fin K) (n : Fin N) :
    losPathResp g p x₀ k n =
      ((Real.sqrt (p.refGain * distToUser g x₀ k n ^ (-p.pathLossExp) *
          p.ricianFactor k n / (p.ricianFactor k n + 1)) : ℝ) : ℂ) *
        Complex.exp (Complex.I *
          ((2 * Real.pi / p.wavelength * distToUser g x₀ k n : ℝ) : ℂ)) := by
  rw [losPathResp]

/-- Realization of complex path coefficients `b_{k,n}^l` and AoDs `θ_{k,n}^l`. -/
@[ext]
structure PathRealization (N K : ℕ) (L : Fin K → Fin N → ℕ) where
  /-- Complex path response `b_{k,n}^l`. -/
  pathResp : ∀ k : Fin K, ∀ n : Fin N, Fin (L k n) → ℂ
  /-- Angle of departure `θ_{k,n}^l ∈ [0, π]`. -/
  aod : ∀ k : Fin K, ∀ n : Fin N, Fin (L k n) → ℝ

/-- Consistency of path index `0` with the deterministic LoS path equations and
`θ_{k,n}^l ∈ [0, π]`. -/
def IsLoSConsistent {N K : ℕ} (g : PassGeometry N K) (p : ChannelParams N K) (x₀ : Fin N → ℝ)
    (r : PathRealization N K p.numPaths) : Prop :=
  (∀ k n (hl : 0 < p.numPaths k n),
    r.aod k n ⟨0, hl⟩ = losAoD g x₀ k n ∧
    r.pathResp k n ⟨0, hl⟩ = losPathResp g p x₀ k n) ∧
  (∀ k n l, r.aod k n l ∈ Set.Icc 0 Real.pi)

theorem isLoSConsistent_def {N K : ℕ} (g : PassGeometry N K) (p : ChannelParams N K)
    (x₀ : Fin N → ℝ) (r : PathRealization N K p.numPaths) :
    IsLoSConsistent g p x₀ r =
      ((∀ k n (hl : 0 < p.numPaths k n),
          r.aod k n ⟨0, hl⟩ = losAoD g x₀ k n ∧
          r.pathResp k n ⟨0, hl⟩ = losPathResp g p x₀ k n) ∧
        (∀ k n l, r.aod k n l ∈ Set.Icc 0 Real.pi)) := by
  rw [IsLoSConsistent]

theorem isLoSConsistent_iff {N K : ℕ} (g : PassGeometry N K) (p : ChannelParams N K)
    (x₀ : Fin N → ℝ) (r : PathRealization N K p.numPaths) :
    IsLoSConsistent g p x₀ r ↔
      (∀ k n (hl : 0 < p.numPaths k n),
        r.aod k n ⟨0, hl⟩ = losAoD g x₀ k n ∧
        r.pathResp k n ⟨0, hl⟩ = losPathResp g p x₀ k n) ∧
      (∀ k n l, r.aod k n l ∈ Set.Icc 0 Real.pi) := by
  rw [isLoSConsistent_def]

/-- Half-variance of the real and imaginary parts of each NLoS complex Gaussian path
`b_{k,n}^l ~ CN(0, β_0 d_{k,n}^{-α} / ((κ_{k,n} + 1)(L_{k,n} - 1)))`. -/
def nlosHalfVar {N K : ℕ} (g : PassGeometry N K) (p : ChannelParams N K) (x₀ : Fin N → ℝ)
    (k : Fin K) (n : Fin N) : NNReal :=
  Real.toNNReal (p.refGain * distToUser g x₀ k n ^ (-p.pathLossExp) /
    (2 * (p.ricianFactor k n + 1) * ((p.numPaths k n : ℝ) - 1)))

theorem nlosHalfVar_def {N K : ℕ} (g : PassGeometry N K) (p : ChannelParams N K)
    (x₀ : Fin N → ℝ) (k : Fin K) (n : Fin N) :
    nlosHalfVar g p x₀ k n =
      Real.toNNReal (p.refGain * distToUser g x₀ k n ^ (-p.pathLossExp) /
        (2 * (p.ricianFactor k n + 1) * ((p.numPaths k n : ℝ) - 1))) := by
  rw [nlosHalfVar]

/-- Statistical Rician law on a probability space `(Ω, P)` generating random NLoS paths
`b_{k,n}^l ~ CN(0, σ²_{k,n})` (with independent centered real/imaginary Gaussians of half-variance)
and `θ_{k,n}^l ~ U[0, π]` for `1 ≤ l.val`, while index `0` matches the deterministic LoS path. -/
structure RicianChannelLaw {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {N K : ℕ} (g : PassGeometry N K) (p : ChannelParams N K) (x₀ : Fin N → ℝ)
    (X : Ω → PathRealization N K p.numPaths) : Prop where
  /-- Underlying measure is a probability measure. -/
  isProb : IsProbabilityMeasure P
  /-- Every realization is LoS-consistent. -/
  losConsistent : ∀ ω, IsLoSConsistent g p x₀ (X ω)
  /-- Real part of NLoS coefficient `b_{k,n}^l` (`1 ≤ l.val`) is centered Gaussian. -/
  nlosReLaw : ∀ k n (l : Fin (p.numPaths k n)), 1 ≤ l.val →
    HasLaw (fun ω ↦ ((X ω).pathResp k n l).re)
      (gaussianReal 0 (nlosHalfVar g p x₀ k n)) P
  /-- Imaginary part of NLoS coefficient `b_{k,n}^l` (`1 ≤ l.val`) is centered Gaussian. -/
  nlosImLaw : ∀ k n (l : Fin (p.numPaths k n)), 1 ≤ l.val →
    HasLaw (fun ω ↦ ((X ω).pathResp k n l).im)
      (gaussianReal 0 (nlosHalfVar g p x₀ k n)) P
  /-- Real and imaginary parts of each NLoS coefficient are independent. -/
  nlosReImIndep : ∀ k n (l : Fin (p.numPaths k n)), 1 ≤ l.val →
    IndepFun (fun ω ↦ ((X ω).pathResp k n l).re)
      (fun ω ↦ ((X ω).pathResp k n l).im) P
  /-- Random AoD `θ_{k,n}^l` (`1 ≤ l.val`) is uniformly distributed on `[0, π]`. -/
  nlosAoDLaw : ∀ k n (l : Fin (p.numPaths k n)), 1 ≤ l.val →
    HasLaw (fun ω ↦ (X ω).aod k n l) (TauCeti.Probability.uniformMeasure 0 Real.pi) P

/-! ### 3. In-Waveguide and Free-Space PASS Channels -/

/-- In-waveguide response `g_n(x_n) = ρ_n exp(j 2π x_n / λ_W)` from Eq. (1). -/
def waveguideResp {N K : ℕ} (p : ChannelParams N K) (n : Fin N) (xn : ℝ) : ℂ :=
  (p.powerScale n : ℂ) *
    Complex.exp (Complex.I * ((2 * Real.pi / p.waveguideWavelength * xn : ℝ) : ℂ))

theorem waveguideResp_def {N K : ℕ} (p : ChannelParams N K) (n : Fin N) (xn : ℝ) :
    waveguideResp p n xn =
      (p.powerScale n : ℂ) *
        Complex.exp (Complex.I * ((2 * Real.pi / p.waveguideWavelength * xn : ℝ) : ℂ)) := by
  rw [waveguideResp]

@[simp]
theorem norm_waveguideResp {N K : ℕ} (p : ChannelParams N K) (n : Fin N) (xn : ℝ) :
    ‖waveguideResp p n xn‖ = |p.powerScale n| := by
  rw [waveguideResp_def, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hexp : ‖Complex.exp (Complex.I * ((2 * Real.pi / p.waveguideWavelength * xn : ℝ) : ℂ))‖ =
      1 := by
    rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
  rw [hexp, mul_one]

/-- Free-space phase-difference vector `f_{k,n}(x_n)` from Eq. (4). -/
def phaseVec {N K : ℕ} (p : ChannelParams N K) (r : PathRealization N K p.numPaths)
    (x₀ : Fin N → ℝ) (k : Fin K) (n : Fin N) (xn : ℝ) : Fin (p.numPaths k n) → ℂ :=
  fun l ↦ Complex.exp (Complex.I *
    ((2 * Real.pi / p.wavelength * (xn - x₀ n) * Real.cos (r.aod k n l) : ℝ) : ℂ))

theorem phaseVec_def {N K : ℕ} (p : ChannelParams N K) (r : PathRealization N K p.numPaths)
    (x₀ : Fin N → ℝ) (k : Fin K) (n : Fin N) (xn : ℝ) :
    phaseVec p r x₀ k n xn = fun l ↦ Complex.exp (Complex.I *
      ((2 * Real.pi / p.wavelength * (xn - x₀ n) * Real.cos (r.aod k n l) : ℝ) : ℂ)) := by
  funext l; rw [phaseVec]

theorem phaseVec_apply {N K : ℕ} (p : ChannelParams N K) (r : PathRealization N K p.numPaths)
    (x₀ : Fin N → ℝ) (k : Fin K) (n : Fin N) (xn : ℝ) (l : Fin (p.numPaths k n)) :
    phaseVec p r x₀ k n xn l = Complex.exp (Complex.I *
      ((2 * Real.pi / p.wavelength * (xn - x₀ n) * Real.cos (r.aod k n l) : ℝ) : ℂ)) := by
  rw [phaseVec]

@[simp]
theorem norm_phaseVec_apply {N K : ℕ} (p : ChannelParams N K) (r : PathRealization N K p.numPaths)
    (x₀ : Fin N → ℝ) (k : Fin K) (n : Fin N) (xn : ℝ) (l : Fin (p.numPaths k n)) :
    ‖phaseVec p r x₀ k n xn l‖ = 1 := by
  rw [phaseVec_apply, mul_comm, Complex.norm_exp_ofReal_mul_I]

/-- Stacked channel phase vector `f_k(x)` of dimension `Σ n, Fin (L_{k,n})` from Eq. (8b). -/
def stackedPhaseVec {N K : ℕ} (p : ChannelParams N K) (r : PathRealization N K p.numPaths)
    (x₀ x : Fin N → ℝ) (k : Fin K) : (n : Fin N) × Fin (p.numPaths k n) → ℂ :=
  fun ⟨n, l⟩ ↦ waveguideResp p n (x n) * phaseVec p r x₀ k n (x n) l

@[simp]
theorem stackedPhaseVec_apply {N K : ℕ} (p : ChannelParams N K)
    (r : PathRealization N K p.numPaths) (x₀ x : Fin N → ℝ) (k : Fin K)
    (idx : (n : Fin N) × Fin (p.numPaths k n)) :
    stackedPhaseVec p r x₀ x k idx =
      waveguideResp p idx.1 (x idx.1) * phaseVec p r x₀ k idx.1 (x idx.1) idx.2 := by
  rw [stackedPhaseVec]

/-- Block-diagonal path-response matrix `B_k` from Eq. (7). -/
def pathResponseMatrix {N K : ℕ} (p : ChannelParams N K) (r : PathRealization N K p.numPaths)
    (k : Fin K) : Matrix ((n : Fin N) × Fin (p.numPaths k n)) (Fin N) ℂ :=
  Matrix.of fun idx n' ↦ if h : idx.1 = n' then r.pathResp k n' (h ▸ idx.2) else 0

@[simp]
theorem pathResponseMatrix_apply {N K : ℕ} (p : ChannelParams N K)
    (r : PathRealization N K p.numPaths) (k : Fin K)
    (idx : (n : Fin N) × Fin (p.numPaths k n)) (n' : Fin N) :
    pathResponseMatrix p r k idx n' =
      if h : idx.1 = n' then r.pathResp k n' (h ▸ idx.2) else 0 := by
  rw [pathResponseMatrix]; rfl

/-- Instantaneous channel vector `h_k(x) = B_k^H f_k(x) ∈ ℂ^N` from Eq. (8a). -/
def userChannel {N K : ℕ} (p : ChannelParams N K) (r : PathRealization N K p.numPaths)
    (x₀ x : Fin N → ℝ) (k : Fin K) : Fin N → ℂ :=
  (pathResponseMatrix p r k)ᴴ *ᵥ stackedPhaseVec p r x₀ x k

theorem userChannel_def {N K : ℕ} (p : ChannelParams N K) (r : PathRealization N K p.numPaths)
    (x₀ x : Fin N → ℝ) (k : Fin K) :
    userChannel p r x₀ x k = (pathResponseMatrix p r k)ᴴ *ᵥ stackedPhaseVec p r x₀ x k := by
  rw [userChannel]

@[simp]
theorem userChannel_apply {N K : ℕ} (p : ChannelParams N K) (r : PathRealization N K p.numPaths)
    (x₀ x : Fin N → ℝ) (k : Fin K) (n : Fin N) :
    userChannel p r x₀ x k n =
      waveguideResp p n (x n) *
        ∑ l : Fin (p.numPaths k n),
          star (r.pathResp k n l) * phaseVec p r x₀ k n (x n) l := by
  classical
  rw [userChannel_def, Matrix.mulVec]
  simp only [dotProduct, Matrix.conjTranspose_apply, pathResponseMatrix_apply,
    stackedPhaseVec_apply]
  rw [Fintype.sum_sigma, Finset.sum_eq_single n]
  · simp only [↓reduceDIte, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    ring
  · intro m _ hm
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    simp [hm]
  · intro hn
    exact (hn (Finset.mem_univ n)).elim

/-- Overall PASS-to-users channel matrix `H(x) = [h_1(x), ..., h_K(x)] ∈ ℂ^{N × K}`. -/
def channelMatrix {N K : ℕ} (p : ChannelParams N K) (r : PathRealization N K p.numPaths)
    (x₀ x : Fin N → ℝ) : Matrix (Fin N) (Fin K) ℂ :=
  Matrix.of fun n k ↦ userChannel p r x₀ x k n

@[simp]
theorem channelMatrix_apply {N K : ℕ} (p : ChannelParams N K)
    (r : PathRealization N K p.numPaths) (x₀ x : Fin N → ℝ) (n : Fin N) (k : Fin K) :
    channelMatrix p r x₀ x n k = userChannel p r x₀ x k n := by
  rw [channelMatrix]; rfl

/-- Statistical CSI LoS channel entry `\bar{h}_k(x^∘)_n` from Eq. (9b). -/
def statChannelVec {N K : ℕ} (g : PassGeometry N K) (p : ChannelParams N K) (x₀ : Fin N → ℝ)
    (k : Fin K) (n : Fin N) : ℂ :=
  ((Real.sqrt (p.refGain * distToUser g x₀ k n ^ (-p.pathLossExp) *
      p.ricianFactor k n / (p.ricianFactor k n + 1)) * p.powerScale n : ℝ) : ℂ) *
    Complex.exp (Complex.I * ((2 * Real.pi *
      (distToUser g x₀ k n / p.wavelength + x₀ n / p.waveguideWavelength) : ℝ) : ℂ))

theorem statChannelVec_def {N K : ℕ} (g : PassGeometry N K) (p : ChannelParams N K)
    (x₀ : Fin N → ℝ) (k : Fin K) (n : Fin N) :
    statChannelVec g p x₀ k n =
      ((Real.sqrt (p.refGain * distToUser g x₀ k n ^ (-p.pathLossExp) *
          p.ricianFactor k n / (p.ricianFactor k n + 1)) * p.powerScale n : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((2 * Real.pi *
          (distToUser g x₀ k n / p.wavelength + x₀ n / p.waveguideWavelength) : ℝ) : ℂ)) := by
  rw [statChannelVec]

/-- Statistical CSI channel matrix `\bar{H}(x^∘) ∈ ℂ^{N × K}` from Eq. (9a). -/
def statChannelMatrix {N K : ℕ} (g : PassGeometry N K) (p : ChannelParams N K)
    (x₀ : Fin N → ℝ) : Matrix (Fin N) (Fin K) ℂ :=
  Matrix.of fun n k ↦ statChannelVec g p x₀ k n

@[simp]
theorem statChannelMatrix_apply {N K : ℕ} (g : PassGeometry N K) (p : ChannelParams N K)
    (x₀ : Fin N → ℝ) (n : Fin N) (k : Fin K) :
    statChannelMatrix g p x₀ n k = statChannelVec g p x₀ k n := by
  rw [statChannelMatrix]; rfl

/-! ### 4. Frobenius Power, Receive SINR, and Achievable Rates -/

/-- Squared Frobenius norm `‖W‖_F² = ∑_{n,k} ‖W_{n,k}‖²` of a transmit beamforming matrix. -/
def frobeniusNormSq {N K : ℕ} (W : Matrix (Fin N) (Fin K) ℂ) : ℝ :=
  ∑ n : Fin N, ∑ k : Fin K, ‖W n k‖ ^ 2

theorem frobeniusNormSq_def {N K : ℕ} (W : Matrix (Fin N) (Fin K) ℂ) :
    frobeniusNormSq W = ∑ n : Fin N, ∑ k : Fin K, ‖W n k‖ ^ 2 := by
  rw [frobeniusNormSq]

theorem frobeniusNormSq_nonneg {N K : ℕ} (W : Matrix (Fin N) (Fin K) ℂ) :
    0 ≤ frobeniusNormSq W := by
  rw [frobeniusNormSq_def]
  positivity

/-- Squared Frobenius norm equals the sum of squared column Euclidean norms. -/
theorem frobeniusNormSq_eq_sum_col {N K : ℕ} (W : Matrix (Fin N) (Fin K) ℂ) :
    frobeniusNormSq W = ∑ k : Fin K, ∑ n : Fin N, ‖W n k‖ ^ 2 := by
  rw [frobeniusNormSq_def, Finset.sum_comm]

/-- Squared Frobenius norm equals the real trace `tr(W^H W).re`. -/
theorem frobeniusNormSq_eq_trace {N K : ℕ} (W : Matrix (Fin N) (Fin K) ℂ) :
    frobeniusNormSq W = (Wᴴ * W).trace.re := by
  rw [frobeniusNormSq_eq_sum_col, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
  have hsq : (star (W n k) * W n k).re = ‖W n k‖ ^ 2 := by
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      Complex.ofReal_re]
  exact hsq.symm

section

open scoped Matrix.Norms.Frobenius

/-- Agreement of `frobeniusNormSq W` with Mathlib's `Matrix.Norms.Frobenius` norm squared. -/
theorem frobeniusNormSq_eq_norm_sq {N K : ℕ} (W : Matrix (Fin N) (Fin K) ℂ) :
    ‖W‖ ^ 2 = frobeniusNormSq W := by
  rw [Matrix.frobenius_norm_def, frobeniusNormSq_def]
  have hnonneg : 0 ≤ ∑ n : Fin N, ∑ k : Fin K, ‖W n k‖ ^ (2 : ℝ) := by positivity
  rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hnonneg]
  norm_num

end

/-- Receive SINR `Γ_k` of user `k` from Eq. (11). -/
def sinr {N K : ℕ} (H W : Matrix (Fin N) (Fin K) ℂ) (σsq : ℝ) (k : Fin K) : ℝ :=
  ‖(Hᴴ * W) k k‖ ^ 2 / ((∑ k' : Fin K with k' ≠ k, ‖(Hᴴ * W) k k'‖ ^ 2) + σsq)

theorem sinr_def {N K : ℕ} (H W : Matrix (Fin N) (Fin K) ℂ) (σsq : ℝ) (k : Fin K) :
    sinr H W σsq k =
      ‖(Hᴴ * W) k k‖ ^ 2 / ((∑ k' : Fin K with k' ≠ k, ‖(Hᴴ * W) k k'‖ ^ 2) + σsq) := by
  rw [sinr]

theorem sinr_nonneg {N K : ℕ} (H W : Matrix (Fin N) (Fin K) ℂ) {σsq : ℝ} (hσ : 0 ≤ σsq)
    (k : Fin K) : 0 ≤ sinr H W σsq k := by
  rw [sinr_def]
  have hden : 0 ≤ (∑ k' ∈ Finset.univ.filter (· ≠ k), ‖(Hᴴ * W) k k'‖ ^ 2) + σsq := by
    positivity
  exact div_nonneg (sq_nonneg _) hden

/-- Instantaneous achievable rate `R_k = log₂(1 + Γ_k)` of user `k`. -/
def achievableRate {N K : ℕ} (H W : Matrix (Fin N) (Fin K) ℂ) (σsq : ℝ) (k : Fin K) : ℝ :=
  Real.logb 2 (1 + sinr H W σsq k)

theorem achievableRate_def {N K : ℕ} (H W : Matrix (Fin N) (Fin K) ℂ) (σsq : ℝ) (k : Fin K) :
    achievableRate H W σsq k = Real.logb 2 (1 + sinr H W σsq k) := by
  rw [achievableRate]

theorem achievableRate_nonneg {N K : ℕ} (H W : Matrix (Fin N) (Fin K) ℂ) {σsq : ℝ}
    (hσ : 0 ≤ σsq) (k : Fin K) : 0 ≤ achievableRate H W σsq k := by
  rw [achievableRate_def]
  exact Real.logb_nonneg (by norm_num) (by linarith [sinr_nonneg H W hσ k])

/-- Minimum instantaneous achievable rate `min_{1 ≤ k ≤ K} R_k` across all users. -/
def minAchievableRate {N K : ℕ} [NeZero K] (H W : Matrix (Fin N) (Fin K) ℂ) (σsq : ℝ) : ℝ :=
  Finset.inf' Finset.univ Finset.univ_nonempty (fun k ↦ achievableRate H W σsq k)

theorem minAchievableRate_def {N K : ℕ} [NeZero K] (H W : Matrix (Fin N) (Fin K) ℂ) (σsq : ℝ) :
    minAchievableRate H W σsq =
      Finset.inf' Finset.univ Finset.univ_nonempty (fun k ↦ achievableRate H W σsq k) := by
  rw [minAchievableRate]

theorem minAchievableRate_le {N K : ℕ} [NeZero K] (H W : Matrix (Fin N) (Fin K) ℂ) (σsq : ℝ)
    (k : Fin K) : minAchievableRate H W σsq ≤ achievableRate H W σsq k := by
  rw [minAchievableRate_def]
  exact Finset.inf'_le _ (Finset.mem_univ k)

theorem le_minAchievableRate_iff {N K : ℕ} [NeZero K] {H W : Matrix (Fin N) (Fin K) ℂ}
    {σsq r : ℝ} :
    r ≤ minAchievableRate H W σsq ↔ ∀ k : Fin K, r ≤ achievableRate H W σsq k := by
  rw [minAchievableRate_def, Finset.le_inf'_iff]
  simp only [Finset.mem_univ, forall_true_left]

/-! ### 5. Non-Degenerate Intended-Domain Witness -/

/-- Non-degenerate 2-waveguide, 2-user PASS geometry matching the paper's domain assumptions. -/
def sampleGeometry : PassGeometry 2 2 where
  sx := 100
  sy := 100
  height := 10
  yCoord := ![0, 100]
  smallLength := ![1, 1]
  userPos := ![WithLp.toLp 2 ![25, 25, 0], WithLp.toLp 2 ![75, 75, 0]]

theorem sampleGeometry_def :
    sampleGeometry =
      { sx := 100
        sy := 100
        height := 10
        yCoord := ![0, 100]
        smallLength := ![1, 1]
        userPos := ![WithLp.toLp 2 ![25, 25, 0], WithLp.toLp 2 ![75, 75, 0]] } := by
  rw [sampleGeometry]

theorem sampleGeometry_isValid : sampleGeometry.IsValid := by
  rw [PassGeometry.isValid_def, sampleGeometry]
  refine ⟨by norm_num, by norm_num, ?_, ?_, ?_⟩
  · intro n; fin_cases n <;> norm_num
  · intro n; fin_cases n <;> norm_num
  · intro k; fin_cases k <;> simp <;> norm_num

/-- Non-degenerate channel parameters matching Table I physical scales. -/
def sampleChannelParams : ChannelParams 2 2 where
  wavelength := 1 / 100
  waveIndex := 7 / 5
  refGain := 1 / 10000
  pathLossExp := 14 / 5
  powerScale := ![1, 1]
  ricianFactor := fun _ _ ↦ 10
  numPaths := fun _ _ ↦ 4

theorem sampleChannelParams_def :
    sampleChannelParams =
      { wavelength := 1 / 100
        waveIndex := 7 / 5
        refGain := 1 / 10000
        pathLossExp := 14 / 5
        powerScale := ![1, 1]
        ricianFactor := fun _ _ ↦ 10
        numPaths := fun _ _ ↦ 4 } := by
  rw [sampleChannelParams]

theorem sampleChannelParams_isValid : sampleChannelParams.IsValid := by
  rw [ChannelParams.isValid_def, sampleChannelParams]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · intro n; fin_cases n <;> norm_num
  · intro k n; norm_num
  · intro k n; norm_num

end Papers.arxiv_2610_30670

end
