module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Mattuschka, Jacopo Bonari, Max von
   Danwitz, Alexander Popp, "Rapid Identification of Moving Contaminant Sources Through
   Physics-Based Modelling", arXiv:2603.12969, https://arxiv.org/abs/2603.12969. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Order.Filter.Extr
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Three-Dimensional Wind Tunnel Geometry and Diffusion Model Calibration

This module formalizes the three-dimensional wind tunnel experimental configuration, computational
buffer-zone geometry, collocation sampling segment, and discrete diffusion-coefficient calibration
problem under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2603_12969.upstreamBuffer`, `Papers.arxiv_2603_12969.downstreamBuffer`,
  `Papers.arxiv_2603_12969.totalStreamwiseBuffer`: upstream
  ($l_{\mathrm{u}} = 5 h_{\mathrm{max}}$), downstream ($l_{\mathrm{d}} = 15 h_{\mathrm{max}}$), and
  total streamwise buffer lengths parameterized by maximum building height $h_{\mathrm{max}}$.
* `Papers.arxiv_2603_12969.windTunnelInletSpeed`,
  `Papers.arxiv_2603_12969.contaminantInletSpeed`,
  `Papers.arxiv_2603_12969.samplingElevation`: wind-tunnel cross-section inlet velocity
  ($1.2\,\mathrm{m/s}$), contaminant-inlet velocity ($4.0\,\mathrm{m/s}$), and horizontal sampling
  plane elevation ($\overline{z} = 0.265\,\mathrm{m}$).
* `Papers.arxiv_2603_12969.calibrationKappa`: six-point logarithmic sweep array
  $\vec{\kappa} = \{10^i \mid i = -5, \dots, 0\} \in \mathbb{R}^6$, together with positivity,
  strict monotonicity, decade geometric progression, and $10^5$ dynamic range.
* `Papers.arxiv_2603_12969.collocationLinePoint`,
  `Papers.arxiv_2603_12969.collocationPoint`: general and specialized three-dimensional
  streamwise collocation sampling points in `EuclideanSpace ℝ (Fin 3)` starting at
  $[0.54, 0.18, 0.27]\,\mathrm{m}$ of length $1.2\,\mathrm{m}$ with $n_{\mathrm{p}} = 11$ points,
  together with endpoint coordinates, $0.12\,\mathrm{m}$ adjacent spacing, transverse invariance,
  injectivity, and Euclidean line-segment membership.
* `Papers.arxiv_2603_12969.ExperimentalSensor`,
  `Papers.arxiv_2603_12969.calibrationObjective`,
  `Papers.arxiv_2603_12969.calibrationMSE`, `Papers.arxiv_2603_12969.piMox`,
  `Papers.arxiv_2603_12969.piPid`: experimental sensor types (MOX and PID) and the discrete
  mean-squared calibration objective $\Pi_{i, j}$, together with Euclidean $L^2$-norm equivalence,
  translation and scaling equivariance, orthogonal reference-residual decomposition, discrete
  minimizer existence and uniqueness, and a three-dimensional steady Gaussian plume witness
  attaining its strict unique global minimum at $\kappa = 10^{-2}$ for both sensors.

## Source correspondence

* Section 4, Subsections 4.1--4.2: wind-tunnel inlet speed, contaminant injection speed, sampling
  elevation $\overline{z}$, and upstream/downstream buffer-zone lengths.
* Section 4.3 (Eqs. (9)--(10)): logarithmic diffusion array $\vec{\kappa}$, eleven-point streamwise
  sampling line in $\mathbb{R}^3$, discrete objective $\Pi_{i, j}$ for SGX Sensortech MiCS-5524 MOX
  and Alphasense PID-AH2 PID sensor readings, and optimal diffusion parameter
  $\kappa = 10^{-2}\,\mathrm{m^2/s}$.
-/

public section

noncomputable section

namespace Papers.arxiv_2603_12969

/-! ### Wind-tunnel buffer-zone geometry and boundary parameters -/

/-- Upstream computational buffer length $l_{\mathrm{u}} = 5 h_{\mathrm{max}}$ as a function of the
maximum building height $h_{\mathrm{max}}$. -/
def upstreamBuffer (hMax : ℝ) : ℝ :=
  5 * hMax

/-- Definitional unfolding of `upstreamBuffer`. -/
theorem upstreamBuffer_def (hMax : ℝ) : upstreamBuffer hMax = 5 * hMax := by
  rfl

/-- Evaluation of `upstreamBuffer`. -/
@[simp, grind =]
theorem upstreamBuffer_apply (hMax : ℝ) : upstreamBuffer hMax = 5 * hMax := by
  rfl

/-- Downstream computational buffer length $l_{\mathrm{d}} = 15 h_{\mathrm{max}}$ as a function of
the maximum building height $h_{\mathrm{max}}$. -/
def downstreamBuffer (hMax : ℝ) : ℝ :=
  15 * hMax

/-- Definitional unfolding of `downstreamBuffer`. -/
theorem downstreamBuffer_def (hMax : ℝ) : downstreamBuffer hMax = 15 * hMax := by
  rfl

/-- Evaluation of `downstreamBuffer`. -/
@[simp, grind =]
theorem downstreamBuffer_apply (hMax : ℝ) : downstreamBuffer hMax = 15 * hMax := by
  rfl

/-- Total streamwise buffer length $l_{\mathrm{u}} + l_{\mathrm{d}}$ added upstream and downstream
of the building array. -/
def totalStreamwiseBuffer (hMax : ℝ) : ℝ :=
  upstreamBuffer hMax + downstreamBuffer hMax

/-- Definitional unfolding of `totalStreamwiseBuffer`. -/
theorem totalStreamwiseBuffer_def (hMax : ℝ) :
    totalStreamwiseBuffer hMax = upstreamBuffer hMax + downstreamBuffer hMax := by
  rfl

/-- Positivity of the upstream buffer length for positive maximum building height. -/
theorem upstreamBuffer_pos {hMax : ℝ} (h : 0 < hMax) : 0 < upstreamBuffer hMax := by
  rw [upstreamBuffer_def]
  positivity

/-- Positivity of the downstream buffer length for positive maximum building height. -/
theorem downstreamBuffer_pos {hMax : ℝ} (h : 0 < hMax) : 0 < downstreamBuffer hMax := by
  rw [downstreamBuffer_def]
  positivity

/-- The downstream buffer length equals three times the upstream buffer length. -/
theorem downstreamBuffer_eq_three_mul_upstreamBuffer (hMax : ℝ) :
    downstreamBuffer hMax = 3 * upstreamBuffer hMax := by
  simp only [downstreamBuffer_apply, upstreamBuffer_apply]
  ring

/-- For positive building height, the upstream buffer is strictly shorter than the downstream
buffer. -/
theorem upstreamBuffer_lt_downstreamBuffer {hMax : ℝ} (h : 0 < hMax) :
    upstreamBuffer hMax < downstreamBuffer hMax := by
  simp only [upstreamBuffer_apply, downstreamBuffer_apply]
  linarith

/-- The combined upstream and downstream streamwise buffer equals twenty maximum building
heights. -/
@[simp, grind =]
theorem totalStreamwiseBuffer_eq_twenty_mul (hMax : ℝ) :
    totalStreamwiseBuffer hMax = 20 * hMax := by
  rw [totalStreamwiseBuffer_def, upstreamBuffer_def, downstreamBuffer_def]
  ring

/-- Positivity of the total streamwise buffer for positive maximum building height. -/
theorem totalStreamwiseBuffer_pos {hMax : ℝ} (h : 0 < hMax) :
    0 < totalStreamwiseBuffer hMax := by
  rw [totalStreamwiseBuffer_eq_twenty_mul]
  positivity

/-- Uniform wind-tunnel cross-section inlet velocity ($1.2\,\mathrm{m/s}$). -/
def windTunnelInletSpeed : ℝ :=
  6 / 5

/-- Definitional unfolding of `windTunnelInletSpeed`. -/
theorem windTunnelInletSpeed_def : windTunnelInletSpeed = 6 / 5 := by
  rfl

/-- Simp evaluation of `windTunnelInletSpeed`. -/
@[simp, grind =]
theorem windTunnelInletSpeed_eq : windTunnelInletSpeed = 6 / 5 := by
  rfl

/-- The wind-tunnel inlet velocity is strictly positive. -/
theorem windTunnelInletSpeed_pos : 0 < windTunnelInletSpeed := by
  rw [windTunnelInletSpeed_def]
  norm_num

/-- Prescribed contaminant injection inlet velocity ($4.0\,\mathrm{m/s}$). -/
def contaminantInletSpeed : ℝ :=
  4

/-- Definitional unfolding of `contaminantInletSpeed`. -/
theorem contaminantInletSpeed_def : contaminantInletSpeed = 4 := by
  rfl

/-- Simp evaluation of `contaminantInletSpeed`. -/
@[simp, grind =]
theorem contaminantInletSpeed_eq : contaminantInletSpeed = 4 := by
  rfl

/-- The contaminant injection speed is strictly positive. -/
theorem contaminantInletSpeed_pos : 0 < contaminantInletSpeed := by
  rw [contaminantInletSpeed_def]
  norm_num

/-- The wind-tunnel ambient inlet speed is strictly smaller than the local contaminant injection
speed. -/
theorem windTunnelInletSpeed_lt_contaminantInletSpeed :
    windTunnelInletSpeed < contaminantInletSpeed := by
  rw [windTunnelInletSpeed_def, contaminantInletSpeed_def]
  norm_num

/-- Horizontal sensor-acquisition plane elevation $\overline{z} = 0.265\,\mathrm{m}$. -/
def samplingElevation : ℝ :=
  265 / 1000

/-- Definitional unfolding of `samplingElevation`. -/
theorem samplingElevation_def : samplingElevation = 265 / 1000 := by
  rfl

/-- Reduced rational value of `samplingElevation`. -/
@[simp, grind =]
theorem samplingElevation_eq : samplingElevation = 53 / 200 := by
  rw [samplingElevation_def]
  norm_num

/-- The horizontal sensor-acquisition elevation is strictly positive. -/
theorem samplingElevation_pos : 0 < samplingElevation := by
  rw [samplingElevation_def]
  norm_num

/-! ### Logarithmic diffusion-coefficient sweep array -/

/-- Six-element logarithmic parameter array
$\vec{\kappa} = \{10^{i - 5} \mid i \in \{0, \dots, 5\}\}$ spanning diffusion coefficients from
$10^{-5}$ to $10^0\,\mathrm{m^2/s}$. -/
def calibrationKappa (i : Fin 6) : ℝ :=
  (10 : ℝ) ^ ((i : ℤ) - 5)

/-- Definitional unfolding of `calibrationKappa`. -/
theorem calibrationKappa_def (i : Fin 6) : calibrationKappa i = (10 : ℝ) ^ ((i : ℤ) - 5) := by
  rfl

/-- Explicit value of `calibrationKappa` at index `0` ($10^{-5}$). -/
@[simp]
theorem calibrationKappa_zero : calibrationKappa 0 = 1 / 100000 := by
  rw [calibrationKappa_def]
  norm_num

/-- Explicit value of `calibrationKappa` at index `1` ($10^{-4}$). -/
@[simp]
theorem calibrationKappa_one : calibrationKappa 1 = 1 / 10000 := by
  rw [calibrationKappa_def]
  norm_num

/-- Explicit value of `calibrationKappa` at index `2` ($10^{-3}$). -/
@[simp]
theorem calibrationKappa_two : calibrationKappa 2 = 1 / 1000 := by
  rw [calibrationKappa_def]
  norm_num

/-- Explicit value of `calibrationKappa` at index `3` ($10^{-2}$, the calibrated optimum). -/
@[simp]
theorem calibrationKappa_three : calibrationKappa 3 = 1 / 100 := by
  rw [calibrationKappa_def]
  norm_num

/-- Representation of the calibrated optimum `calibrationKappa 3` as $10^{-2}$. -/
theorem calibrationKappa_three_eq_zpow : calibrationKappa 3 = (10 : ℝ) ^ (-2 : ℤ) := by
  rw [calibrationKappa_three]
  norm_num

/-- Explicit value of `calibrationKappa` at index `4` ($10^{-1}$). -/
@[simp]
theorem calibrationKappa_four : calibrationKappa 4 = 1 / 10 := by
  rw [calibrationKappa_def]
  norm_num

/-- Explicit value of `calibrationKappa` at index `5` ($10^0 = 1$). -/
@[simp]
theorem calibrationKappa_five : calibrationKappa 5 = 1 := by
  rw [calibrationKappa_def]
  norm_num

/-- Every candidate diffusion coefficient in `calibrationKappa` is strictly positive. -/
theorem calibrationKappa_pos (i : Fin 6) : 0 < calibrationKappa i := by
  rw [calibrationKappa_def]
  positivity

/-- Every candidate diffusion coefficient in `calibrationKappa` is nonzero. -/
theorem calibrationKappa_ne_zero (i : Fin 6) : calibrationKappa i ≠ 0 :=
  (calibrationKappa_pos i).ne'

/-- The logarithmic diffusion sweep `calibrationKappa` is strictly increasing. -/
theorem calibrationKappa_strictMono : StrictMono calibrationKappa := by
  intro i j hij
  rw [calibrationKappa_def, calibrationKappa_def]
  refine zpow_right_strictMono₀ (by norm_num : (1 : ℝ) < 10) ?_
  have hij' : (i.val : ℤ) < (j.val : ℤ) := Int.ofNat_lt.mpr hij
  omega

/-- Distinct sweep indices yield distinct diffusion coefficients. -/
theorem calibrationKappa_injective : Function.Injective calibrationKappa :=
  calibrationKappa_strictMono.injective

/-- Adjacent entries of `calibrationKappa` form a geometric progression with ratio $10$. -/
theorem calibrationKappa_succ (i : Fin 5) :
    calibrationKappa i.succ = 10 * calibrationKappa i.castSucc := by
  rw [calibrationKappa_def, calibrationKappa_def, Fin.val_succ, Fin.val_castSucc]
  have hexp : ((i.val + 1 : ℕ) : ℤ) - 5 = 1 + ((i.val : ℤ) - 5) := by omega
  rw [hexp, zpow_add₀ (by norm_num : (10 : ℝ) ≠ 0), zpow_one]

/-- The ratio between the largest and smallest candidate diffusion coefficients is $10^5$. -/
theorem calibrationKappa_dynamic_range :
    calibrationKappa 5 / calibrationKappa 0 = 10 ^ 5 := by
  rw [calibrationKappa_five, calibrationKappa_zero]
  norm_num

/-! ### Three-dimensional streamwise collocation sampling line -/

/-- Uniformly spaced collocation point with index `m` along a line segment of length `len`
starting at `xStart` in `EuclideanSpace ℝ (Fin 3)` and directed along the positive first coordinate
axis. -/
def collocationLinePoint (xStart : EuclideanSpace ℝ (Fin 3)) (len : ℝ) (np : ℕ)
    (m : Fin np) : EuclideanSpace ℝ (Fin 3) :=
  xStart + (((m : ℝ) / ((np : ℝ) - 1)) * len) • EuclideanSpace.single 0 (1 : ℝ)

/-- Definitional unfolding of `collocationLinePoint`. -/
theorem collocationLinePoint_def (xStart : EuclideanSpace ℝ (Fin 3)) (len : ℝ) (np : ℕ)
    (m : Fin np) :
    collocationLinePoint xStart len np m =
      xStart + (((m : ℝ) / ((np : ℝ) - 1)) * len) • EuclideanSpace.single 0 (1 : ℝ) := by
  rfl

/-- The initial collocation point (`m = 0`) coincides with `xStart`. -/
@[simp, grind =]
theorem collocationLinePoint_zero {np : ℕ} [NeZero np] (xStart : EuclideanSpace ℝ (Fin 3))
    (len : ℝ) : collocationLinePoint xStart len np 0 = xStart := by
  rw [collocationLinePoint_def]
  simp

/-- Streamwise (`x`) coordinate of `collocationLinePoint`. -/
@[simp, grind =]
theorem collocationLinePoint_coord_zero (xStart : EuclideanSpace ℝ (Fin 3)) (len : ℝ) (np : ℕ)
    (m : Fin np) :
    collocationLinePoint xStart len np m 0 = xStart 0 + ((m : ℝ) / ((np : ℝ) - 1)) * len := by
  rw [collocationLinePoint_def]
  simp

/-- Lateral (`y`) coordinate of `collocationLinePoint` is invariant along the sampling line. -/
@[simp, grind =]
theorem collocationLinePoint_coord_one (xStart : EuclideanSpace ℝ (Fin 3)) (len : ℝ) (np : ℕ)
    (m : Fin np) :
    collocationLinePoint xStart len np m 1 = xStart 1 := by
  rw [collocationLinePoint_def]
  simp

/-- Vertical (`z`) coordinate of `collocationLinePoint` is invariant along the sampling line. -/
@[simp, grind =]
theorem collocationLinePoint_coord_two (xStart : EuclideanSpace ℝ (Fin 3)) (len : ℝ) (np : ℕ)
    (m : Fin np) :
    collocationLinePoint xStart len np m 2 = xStart 2 := by
  rw [collocationLinePoint_def]
  simp

/-- Terminal collocation point (`m = np - 1`) when `1 < np`, displaced by `len` along the positive
first coordinate axis. -/
theorem collocationLinePoint_last {np : ℕ} (hnp : 1 < np) (xStart : EuclideanSpace ℝ (Fin 3))
    (len : ℝ) :
    collocationLinePoint xStart len np ⟨np - 1, Nat.sub_lt (Nat.zero_lt_of_lt hnp) Nat.one_pos⟩ =
      xStart + len • EuclideanSpace.single 0 (1 : ℝ) := by
  rw [collocationLinePoint_def]
  have hle : 1 ≤ np := Nat.le_of_lt hnp
  have hsub_ne : (np : ℝ) - 1 ≠ 0 := by
    have hgt : (1 : ℝ) < (np : ℝ) := Nat.one_lt_cast.mpr hnp
    linarith
  rw [Nat.cast_sub hle, Nat.cast_one, div_self hsub_ne, one_mul]

/-- Euclidean norm of a scalar multiple of the first standard basis vector in
`EuclideanSpace ℝ (Fin 3)`. -/
private theorem norm_smul_single_zero (c : ℝ) :
    ‖c • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)‖ = |c| := by
  rw [norm_smul, Real.norm_eq_abs, (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 3)).1 0,
    mul_one]

/-- Euclidean distance between the terminal and initial points of `collocationLinePoint` equals
`len` whenever `1 < np` and `0 < len`. -/
theorem collocationLinePoint_total_length {np : ℕ} (hnp : 1 < np)
    (xStart : EuclideanSpace ℝ (Fin 3)) {len : ℝ} (hlen : 0 < len) :
    ‖collocationLinePoint xStart len np ⟨np - 1, Nat.sub_lt (Nat.zero_lt_of_lt hnp) Nat.one_pos⟩ -
        collocationLinePoint xStart len np ⟨0, Nat.zero_lt_of_lt hnp⟩‖ = len := by
  have : NeZero np := ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt hnp)⟩
  change ‖collocationLinePoint xStart len np
      ⟨np - 1, Nat.sub_lt (Nat.zero_lt_of_lt hnp) Nat.one_pos⟩ -
      collocationLinePoint xStart len np 0‖ = len
  rw [collocationLinePoint_last hnp, collocationLinePoint_zero, add_sub_cancel_left,
    norm_smul_single_zero, abs_of_pos hlen]

/-- Uniform Euclidean spacing `len / (np - 1)` between consecutive points of
`collocationLinePoint`. -/
theorem collocationLinePoint_adjacent_spacing {n : ℕ} (hn : 0 < n)
    (xStart : EuclideanSpace ℝ (Fin 3)) {len : ℝ} (hlen : 0 < len) (m : Fin n) :
    ‖collocationLinePoint xStart len (n + 1) m.succ -
        collocationLinePoint xStart len (n + 1) m.castSucc‖ = len / (n : ℝ) := by
  rw [collocationLinePoint_def, collocationLinePoint_def, add_sub_add_left_eq_sub, ← sub_smul,
    norm_smul_single_zero]
  simp only [Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  have hdiff :
      (((m.val : ℝ) + 1) / (n : ℝ)) * len - ((m.val : ℝ) / (n : ℝ)) * len = len / (n : ℝ) := by
    field_simp [hn_ne]
    ring
  rw [hdiff, abs_of_pos (div_pos hlen (Nat.cast_pos.mpr hn))]

/-- Strict monotonicity of the streamwise coordinate along `collocationLinePoint` for `1 < np` and
`0 < len`. -/
theorem collocationLinePoint_coord_zero_strictMono {np : ℕ} (hnp : 1 < np)
    (xStart : EuclideanSpace ℝ (Fin 3)) {len : ℝ} (hlen : 0 < len) :
    StrictMono (fun m : Fin np ↦ collocationLinePoint xStart len np m 0) := by
  intro i j hij
  simp only [collocationLinePoint_coord_zero, add_lt_add_iff_left]
  have hden : 0 < (np : ℝ) - 1 := by
    have hgt : (1 : ℝ) < (np : ℝ) := Nat.one_lt_cast.mpr hnp
    linarith
  have hij' : (i.val : ℝ) < (j.val : ℝ) := Nat.cast_lt.mpr hij
  exact mul_lt_mul_of_pos_right (div_lt_div_of_pos_right hij' hden) hlen

/-- Injectivity of `collocationLinePoint` for `1 < np` and `0 < len`. -/
theorem collocationLinePoint_injective {np : ℕ} (hnp : 1 < np) (xStart : EuclideanSpace ℝ (Fin 3))
    {len : ℝ} (hlen : 0 < len) : Function.Injective (collocationLinePoint xStart len np) := by
  intro i j hij
  exact (collocationLinePoint_coord_zero_strictMono hnp xStart hlen).injective
    (congrArg (fun p ↦ p 0) hij)

/-- Every point of `collocationLinePoint` lies in the closed Euclidean segment joining its initial
and terminal points. -/
theorem collocationLinePoint_mem_segment {np : ℕ} (hnp : 1 < np)
    (xStart : EuclideanSpace ℝ (Fin 3)) (len : ℝ) (m : Fin np) :
    collocationLinePoint xStart len np m ∈
      segment ℝ (collocationLinePoint xStart len np ⟨0, Nat.zero_lt_of_lt hnp⟩)
        (collocationLinePoint xStart len np
          ⟨np - 1, Nat.sub_lt (Nat.zero_lt_of_lt hnp) Nat.one_pos⟩) := by
  have : NeZero np := ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt hnp)⟩
  change collocationLinePoint xStart len np m ∈
    segment ℝ (collocationLinePoint xStart len np 0)
      (collocationLinePoint xStart len np
        ⟨np - 1, Nat.sub_lt (Nat.zero_lt_of_lt hnp) Nat.one_pos⟩)
  rw [collocationLinePoint_zero, collocationLinePoint_last hnp, segment_eq_image]
  let t : ℝ := (m : ℝ) / ((np : ℝ) - 1)
  have hden : 0 < (np : ℝ) - 1 := by
    have hgt : (1 : ℝ) < (np : ℝ) := Nat.one_lt_cast.mpr hnp
    linarith
  have ht0 : 0 ≤ t := div_nonneg (Nat.cast_nonneg m.val) hden.le
  have ht1 : t ≤ 1 := by
    rw [div_le_one hden]
    have hm : m.val ≤ np - 1 := Nat.le_sub_one_of_lt m.isLt
    have hm' : (m.val : ℝ) ≤ ((np - 1 : ℕ) : ℝ) := Nat.cast_le.mpr hm
    rwa [Nat.cast_sub (Nat.le_of_lt hnp), Nat.cast_one] at hm'
  refine ⟨t, ⟨ht0, ht1⟩, ?_⟩
  rw [collocationLinePoint_def]
  ext k
  simp [t]
  ring

/-- Number of collocation sampling points ($n_{\mathrm{p}} = 11$) along the wind-tunnel virtual
probe line. -/
@[expose]
def numCollocationPoints : ℕ :=
  11

/-- Definitional unfolding of `numCollocationPoints`. -/
theorem numCollocationPoints_def : numCollocationPoints = 11 := by
  rfl

instance : NeZero numCollocationPoints :=
  ⟨by decide⟩

/-- `numCollocationPoints` strictly exceeds `1`. -/
theorem one_lt_numCollocationPoints : 1 < numCollocationPoints := by
  decide

/-- Starting point $[0.54, 0.18, 0.27]\,\mathrm{m}$ of the three-dimensional collocation line in
`EuclideanSpace ℝ (Fin 3)`. -/
def collocationStart : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![54 / 100, 18 / 100, 27 / 100]

/-- Definitional unfolding of `collocationStart`. -/
theorem collocationStart_def :
    collocationStart = WithLp.toLp 2 ![54 / 100, 18 / 100, 27 / 100] := by
  rfl

/-- Streamwise (`x`) coordinate of `collocationStart`. -/
@[simp, grind =]
theorem collocationStart_coord_zero : collocationStart 0 = 54 / 100 := by
  rfl

/-- Lateral (`y`) coordinate of `collocationStart`. -/
@[simp, grind =]
theorem collocationStart_coord_one : collocationStart 1 = 18 / 100 := by
  rfl

/-- Vertical (`z`) coordinate of `collocationStart`. -/
@[simp, grind =]
theorem collocationStart_coord_two : collocationStart 2 = 27 / 100 := by
  rfl

/-- Total length $l = 1.2\,\mathrm{m}$ of the streamwise collocation sampling line. -/
def collocationLength : ℝ :=
  6 / 5

/-- Definitional unfolding of `collocationLength`. -/
theorem collocationLength_def : collocationLength = 6 / 5 := by
  rfl

/-- Simp evaluation of `collocationLength`. -/
@[simp, grind =]
theorem collocationLength_eq : collocationLength = 6 / 5 := by
  rfl

/-- Positivity of `collocationLength`. -/
theorem collocationLength_pos : 0 < collocationLength := by
  rw [collocationLength_def]
  norm_num

/-- The `m`-th collocation sampling point (`m : Fin 11`) along the wind-tunnel virtual probe line
in `EuclideanSpace ℝ (Fin 3)`. -/
def collocationPoint (m : Fin numCollocationPoints) : EuclideanSpace ℝ (Fin 3) :=
  collocationLinePoint collocationStart collocationLength numCollocationPoints m

/-- Definitional unfolding of `collocationPoint`. -/
theorem collocationPoint_def (m : Fin numCollocationPoints) :
    collocationPoint m =
      collocationLinePoint collocationStart collocationLength numCollocationPoints m := by
  rfl

/-- The initial wind-tunnel collocation point coincides with `collocationStart`. -/
@[simp, grind =]
theorem collocationPoint_zero : collocationPoint 0 = collocationStart := by
  rw [collocationPoint_def, collocationLinePoint_zero]

/-- Streamwise (`x`) coordinate of the `m`-th wind-tunnel collocation point:
$0.54 + 0.12 m\,\mathrm{m}$. -/
@[simp, grind =]
theorem collocationPoint_coord_zero (m : Fin numCollocationPoints) :
    collocationPoint m 0 = 54 / 100 + (3 / 25) * (m : ℝ) := by
  rw [collocationPoint_def, collocationLinePoint_coord_zero, collocationStart_coord_zero,
    collocationLength_def]
  change 54 / 100 + ((m : ℝ) / ((11 : ℝ) - 1)) * (6 / 5) = 54 / 100 + (3 / 25) * (m : ℝ)
  ring

/-- Lateral (`y`) coordinate invariance of `collocationPoint` ($0.18\,\mathrm{m}$). -/
@[simp, grind =]
theorem collocationPoint_coord_one (m : Fin numCollocationPoints) :
    collocationPoint m 1 = 18 / 100 := by
  rw [collocationPoint_def, collocationLinePoint_coord_one, collocationStart_coord_one]

/-- Vertical (`z`) coordinate invariance of `collocationPoint` ($0.27\,\mathrm{m}$). -/
@[simp, grind =]
theorem collocationPoint_coord_two (m : Fin numCollocationPoints) :
    collocationPoint m 2 = 27 / 100 := by
  rw [collocationPoint_def, collocationLinePoint_coord_two, collocationStart_coord_two]

/-- Terminal wind-tunnel collocation point (`m = 10`) has coordinates
$[1.74, 0.18, 0.27]\,\mathrm{m}$. -/
theorem collocationPoint_last :
    collocationPoint ⟨10, by decide⟩ = WithLp.toLp 2 ![174 / 100, 18 / 100, 27 / 100] := by
  ext i
  fin_cases i
  · simp
    norm_num
  · simp
  · simp

/-- Streamwise coordinate of every `collocationPoint` is bounded between $0.54\,\mathrm{m}$ and
$1.74\,\mathrm{m}$. -/
theorem collocationPoint_coord_zero_bounds (m : Fin numCollocationPoints) :
    54 / 100 ≤ collocationPoint m 0 ∧ collocationPoint m 0 ≤ 174 / 100 := by
  rw [collocationPoint_coord_zero]
  have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m.val
  have hm10 : (m : ℝ) ≤ 10 := by
    have hlt : m.val ≤ 10 := Nat.le_of_lt_succ m.isLt
    exact_mod_cast hlt
  constructor <;> linarith

/-- Streamwise coordinate of every `collocationPoint` is strictly positive. -/
theorem collocationPoint_coord_zero_pos (m : Fin numCollocationPoints) :
    0 < collocationPoint m 0 := by
  have h := (collocationPoint_coord_zero_bounds m).1
  linarith

/-- Total Euclidean length between the terminal and initial `collocationPoint` equals
`collocationLength` ($1.2\,\mathrm{m}$). -/
theorem collocationPoint_total_length :
    ‖collocationPoint ⟨10, by decide⟩ - collocationPoint 0‖ = collocationLength := by
  rw [collocationPoint_def, collocationPoint_def]
  exact collocationLinePoint_total_length one_lt_numCollocationPoints collocationStart
    collocationLength_pos

/-- Uniform adjacent Euclidean point spacing of $0.12\,\mathrm{m}$ (`3 / 25`) along
`collocationPoint`. -/
theorem collocationPoint_adjacent_spacing (m : Fin 10) :
    ‖collocationPoint m.succ - collocationPoint m.castSucc‖ = 3 / 25 := by
  have h := collocationLinePoint_adjacent_spacing (by decide : 0 < 10) collocationStart
    collocationLength_pos m
  rw [collocationLength_def] at h
  norm_num at h
  exact h

/-- Strict monotonicity of the streamwise coordinate along `collocationPoint`. -/
theorem collocationPoint_coord_zero_strictMono :
    StrictMono (fun m : Fin numCollocationPoints ↦ collocationPoint m 0) :=
  collocationLinePoint_coord_zero_strictMono one_lt_numCollocationPoints collocationStart
    collocationLength_pos

/-- Distinct indices map to distinct points in `EuclideanSpace ℝ (Fin 3)` under
`collocationPoint`. -/
theorem collocationPoint_injective : Function.Injective collocationPoint :=
  collocationLinePoint_injective one_lt_numCollocationPoints collocationStart collocationLength_pos

/-- Every `collocationPoint` belongs to the closed Euclidean line segment joining the initial and
terminal collocation points. -/
theorem collocationPoint_mem_segment (m : Fin numCollocationPoints) :
    collocationPoint m ∈ segment ℝ (collocationPoint 0) (collocationPoint ⟨10, by decide⟩) := by
  rw [collocationPoint_def, collocationPoint_def, collocationPoint_def]
  exact collocationLinePoint_mem_segment one_lt_numCollocationPoints collocationStart
    collocationLength m

/-! ### Discrete calibration cost objective for MOX and PID sensors -/

/-- Experimental gas-concentration sensor modalities used in the wind-tunnel campaign:
metal-oxide semiconductor (`mox`, SGX Sensortech MiCS-5524) and photoionization detector
(`pid`, Alphasense PID-AH2). -/
inductive ExperimentalSensor : Type
  | mox
  | pid
  deriving DecidableEq, Repr

instance : Fintype ExperimentalSensor where
  elems := {.mox, .pid}
  complete x := by cases x <;> simp

/-- There are exactly two experimental sensor types. -/
@[simp]
theorem card_experimentalSensor : Fintype.card ExperimentalSensor = 2 := by
  rfl

/-- The MOX and PID sensor tags are distinct. -/
theorem ExperimentalSensor.mox_ne_pid : ExperimentalSensor.mox ≠ ExperimentalSensor.pid := by
  decide

/-- Discrete calibration cost objective
$\Pi_{i, j} = \frac{1}{N} \sum_{l} (c^{\mathrm{s}}_l(\kappa_i) - c^{\mathrm{e}}_{l, j})^2$
comparing simulated concentration profile `cs i` against experimental sensor readings `ce j` across
`np` collocation points with normalization factor `N`. -/
def calibrationObjective {ι : Type*} {np : ℕ} (N : ℝ) (cs : ι → Fin np → ℝ)
    (ce : ExperimentalSensor → Fin np → ℝ) (i : ι) (j : ExperimentalSensor) : ℝ :=
  (1 / N) * ∑ l : Fin np, (cs i l - ce j l) ^ 2

/-- Definitional unfolding of `calibrationObjective`. -/
theorem calibrationObjective_def {ι : Type*} {np : ℕ} (N : ℝ) (cs : ι → Fin np → ℝ)
    (ce : ExperimentalSensor → Fin np → ℝ) (i : ι) (j : ExperimentalSensor) :
    calibrationObjective N cs ce i j = (1 / N) * ∑ l : Fin np, (cs i l - ce j l) ^ 2 := by
  rfl

/-- Canonical mean-squared calibration error over the six candidate diffusion coefficients and
eleven collocation points ($N = n_{\mathrm{p}} = 11$). -/
def calibrationMSE (cs : Fin 6 → Fin numCollocationPoints → ℝ)
    (ce : ExperimentalSensor → Fin numCollocationPoints → ℝ) (i : Fin 6)
    (j : ExperimentalSensor) : ℝ :=
  calibrationObjective (numCollocationPoints : ℝ) cs ce i j

/-- Definitional unfolding of `calibrationMSE`. -/
theorem calibrationMSE_def (cs : Fin 6 → Fin numCollocationPoints → ℝ)
    (ce : ExperimentalSensor → Fin numCollocationPoints → ℝ) (i : Fin 6)
    (j : ExperimentalSensor) :
    calibrationMSE cs ce i j = calibrationObjective (numCollocationPoints : ℝ) cs ce i j := by
  rfl

/-- Objective array $\boldsymbol{\Pi}_{\mathrm{m}}$ evaluating `calibrationMSE` against the MOX
sensor readings across the six candidate diffusion coefficients. -/
def piMox (cs : Fin 6 → Fin numCollocationPoints → ℝ)
    (ce : ExperimentalSensor → Fin numCollocationPoints → ℝ) (i : Fin 6) : ℝ :=
  calibrationMSE cs ce i .mox

/-- Definitional unfolding of `piMox`. -/
theorem piMox_def (cs : Fin 6 → Fin numCollocationPoints → ℝ)
    (ce : ExperimentalSensor → Fin numCollocationPoints → ℝ) (i : Fin 6) :
    piMox cs ce i = calibrationMSE cs ce i .mox := by
  rfl

/-- Objective array $\boldsymbol{\Pi}_{\mathrm{p}}$ evaluating `calibrationMSE` against the PID
sensor readings across the six candidate diffusion coefficients. -/
def piPid (cs : Fin 6 → Fin numCollocationPoints → ℝ)
    (ce : ExperimentalSensor → Fin numCollocationPoints → ℝ) (i : Fin 6) : ℝ :=
  calibrationMSE cs ce i .pid

/-- Definitional unfolding of `piPid`. -/
theorem piPid_def (cs : Fin 6 → Fin numCollocationPoints → ℝ)
    (ce : ExperimentalSensor → Fin numCollocationPoints → ℝ) (i : Fin 6) :
    piPid cs ce i = calibrationMSE cs ce i .pid := by
  rfl

/-- Nonnegativity of `calibrationObjective` for positive normalization `0 < N`. -/
theorem calibrationObjective_nonneg {ι : Type*} {np : ℕ} {N : ℝ} (hN : 0 < N)
    (cs : ι → Fin np → ℝ) (ce : ExperimentalSensor → Fin np → ℝ) (i : ι)
    (j : ExperimentalSensor) : 0 ≤ calibrationObjective N cs ce i j := by
  rw [calibrationObjective_def]
  exact mul_nonneg (one_div_nonneg.mpr hN.le) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Nonnegativity of `calibrationMSE`. -/
theorem calibrationMSE_nonneg (cs : Fin 6 → Fin numCollocationPoints → ℝ)
    (ce : ExperimentalSensor → Fin numCollocationPoints → ℝ) (i : Fin 6)
    (j : ExperimentalSensor) : 0 ≤ calibrationMSE cs ce i j :=
  calibrationObjective_nonneg (by rw [numCollocationPoints_def]; norm_num) cs ce i j

/-- Nonnegativity of the MOX calibration objective `piMox`. -/
theorem piMox_nonneg (cs : Fin 6 → Fin numCollocationPoints → ℝ)
    (ce : ExperimentalSensor → Fin numCollocationPoints → ℝ) (i : Fin 6) :
    0 ≤ piMox cs ce i :=
  calibrationMSE_nonneg cs ce i .mox

/-- Nonnegativity of the PID calibration objective `piPid`. -/
theorem piPid_nonneg (cs : Fin 6 → Fin numCollocationPoints → ℝ)
    (ce : ExperimentalSensor → Fin numCollocationPoints → ℝ) (i : Fin 6) :
    0 ≤ piPid cs ce i :=
  calibrationMSE_nonneg cs ce i .pid

/-- For `0 < N`, `calibrationObjective` vanishes if and only if the simulated concentration profile
matches the experimental sensor profile at every collocation point. -/
theorem calibrationObjective_eq_zero_iff {ι : Type*} {np : ℕ} {N : ℝ} (hN : 0 < N)
    (cs : ι → Fin np → ℝ) (ce : ExperimentalSensor → Fin np → ℝ) (i : ι)
    (j : ExperimentalSensor) :
    calibrationObjective N cs ce i j = 0 ↔ ∀ l : Fin np, cs i l = ce j l := by
  rw [calibrationObjective_def, mul_eq_zero]
  have hN_ne : (1 : ℝ) / N ≠ 0 := one_div_ne_zero hN.ne'
  simp only [hN_ne, false_or]
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  simp [sub_eq_zero]

/-- `calibrationMSE` vanishes if and only if simulated and measured concentrations agree at all
eleven collocation points. -/
theorem calibrationMSE_eq_zero_iff (cs : Fin 6 → Fin numCollocationPoints → ℝ)
    (ce : ExperimentalSensor → Fin numCollocationPoints → ℝ) (i : Fin 6)
    (j : ExperimentalSensor) :
    calibrationMSE cs ce i j = 0 ↔ ∀ l : Fin numCollocationPoints, cs i l = ce j l :=
  calibrationObjective_eq_zero_iff (by rw [numCollocationPoints_def]; norm_num) cs ce i j

/-- Euclidean $L^2$-norm representation of `calibrationObjective` on
`EuclideanSpace ℝ (Fin np)`. -/
theorem calibrationObjective_eq_div_norm_sq {ι : Type*} {np : ℕ} (N : ℝ) (cs : ι → Fin np → ℝ)
    (ce : ExperimentalSensor → Fin np → ℝ) (i : ι) (j : ExperimentalSensor) :
    calibrationObjective N cs ce i j =
      (1 / N) * ‖WithLp.toLp 2 (cs i) - WithLp.toLp 2 (ce j)‖ ^ 2 := by
  rw [calibrationObjective_def, EuclideanSpace.real_norm_sq_eq]
  rfl

/-- Simultaneous pointwise translation invariance of `calibrationObjective`. -/
theorem calibrationObjective_translate {ι : Type*} {np : ℕ} (N : ℝ) (cs : ι → Fin np → ℝ)
    (ce : ExperimentalSensor → Fin np → ℝ) (shift : Fin np → ℝ) (i : ι)
    (j : ExperimentalSensor) :
    calibrationObjective N (fun i' l ↦ cs i' l + shift l) (fun j' l ↦ ce j' l + shift l) i j =
      calibrationObjective N cs ce i j := by
  simp only [calibrationObjective_def, add_sub_add_right_eq_sub]

/-- Quadratic homogeneity of `calibrationObjective` under simultaneous amplitude scaling of
simulated and experimental concentration profiles. -/
theorem calibrationObjective_scale {ι : Type*} {np : ℕ} (N : ℝ) (c : ℝ) (cs : ι → Fin np → ℝ)
    (ce : ExperimentalSensor → Fin np → ℝ) (i : ι) (j : ExperimentalSensor) :
    calibrationObjective N (fun i' l ↦ c * cs i' l) (fun j' l ↦ c * ce j' l) i j =
      c ^ 2 * calibrationObjective N cs ce i j := by
  rw [calibrationObjective_def, calibrationObjective_def]
  have hsum :
      ∑ l : Fin np, (c * cs i l - c * ce j l) ^ 2 =
        c ^ 2 * ∑ l : Fin np, (cs i l - ce j l) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    ring
  rw [hsum]
  ring

/-- Exact decomposition of `calibrationObjective` relative to a reference profile `cRef` into
model-reference discrepancy, sensor-noise variance, and Euclidean inner-product cross term. -/
theorem calibrationObjective_reference_decomp {ι : Type*} {np : ℕ} (N : ℝ) (cs : ι → Fin np → ℝ)
    (ce : ExperimentalSensor → Fin np → ℝ) (cRef : Fin np → ℝ) (i : ι)
    (j : ExperimentalSensor) :
    calibrationObjective N cs ce i j =
      calibrationObjective N cs (fun _ ↦ cRef) i j +
        calibrationObjective N (fun _ : Unit ↦ cRef) ce () j +
        (2 / N) * inner ℝ (WithLp.toLp 2 (cs i) - WithLp.toLp 2 cRef)
          (WithLp.toLp 2 cRef - WithLp.toLp 2 (ce j)) := by
  simp only [calibrationObjective_def, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  have hsum :
      ∑ l : Fin np, (cs i l - ce j l) ^ 2 =
        (∑ l : Fin np, (cs i l - cRef l) ^ 2) + (∑ l : Fin np, (cRef l - ce j l) ^ 2) +
          2 * ∑ l : Fin np, (cRef l - ce j l) * (cs i l - cRef l) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    ring
  change (1 / N) * ∑ l : Fin np, (cs i l - ce j l) ^ 2 =
    (1 / N) * (∑ l : Fin np, (cs i l - cRef l) ^ 2) +
      (1 / N) * (∑ l : Fin np, (cRef l - ce j l) ^ 2) +
      (2 / N) * ∑ l : Fin np, (cRef l - ce j l) * (cs i l - cRef l)
  rw [hsum]
  ring

/-- Orthogonal bias-variance decomposition: when the measurement residual `cRef - ce j` is
orthogonal in `EuclideanSpace ℝ (Fin np)` to the model discrepancy `cs i - cRef`, the objective
splits additively into noiseless model error plus pure measurement-noise variance. -/
theorem calibrationObjective_orthogonal_decomp {ι : Type*} {np : ℕ} (N : ℝ) (cs : ι → Fin np → ℝ)
    (ce : ExperimentalSensor → Fin np → ℝ) (cRef : Fin np → ℝ) (i : ι)
    (j : ExperimentalSensor)
    (horth : inner ℝ (WithLp.toLp 2 (cs i) - WithLp.toLp 2 cRef)
      (WithLp.toLp 2 cRef - WithLp.toLp 2 (ce j)) = 0) :
    calibrationObjective N cs ce i j =
      calibrationObjective N cs (fun _ ↦ cRef) i j +
        calibrationObjective N (fun _ : Unit ↦ cRef) ce () j := by
  rw [calibrationObjective_reference_decomp N cs ce cRef i j, horth, mul_zero, add_zero]

/-! ### Discrete optimal parameter existence, uniqueness, and 3D Gaussian plume witness -/

/-- Predicate asserting that candidate `iStar` strictly dominates every other candidate parameter
for `calibrationObjective`. -/
def IsStrictCalibrationMinimizer {ι : Type*} {np : ℕ} (N : ℝ) (cs : ι → Fin np → ℝ)
    (ce : ExperimentalSensor → Fin np → ℝ) (j : ExperimentalSensor) (iStar : ι) : Prop :=
  ∀ i : ι, i ≠ iStar → calibrationObjective N cs ce iStar j < calibrationObjective N cs ce i j

/-- Definitional unfolding of `IsStrictCalibrationMinimizer`. -/
theorem isStrictCalibrationMinimizer_def {ι : Type*} {np : ℕ} (N : ℝ) (cs : ι → Fin np → ℝ)
    (ce : ExperimentalSensor → Fin np → ℝ) (j : ExperimentalSensor) (iStar : ι) :
    IsStrictCalibrationMinimizer N cs ce j iStar =
      (∀ i : ι, i ≠ iStar →
        calibrationObjective N cs ce iStar j < calibrationObjective N cs ce i j) := by
  rfl

/-- Characterization of `IsStrictCalibrationMinimizer`. -/
@[simp, grind =]
theorem isStrictCalibrationMinimizer_iff {ι : Type*} {np : ℕ} (N : ℝ) (cs : ι → Fin np → ℝ)
    (ce : ExperimentalSensor → Fin np → ℝ) (j : ExperimentalSensor) (iStar : ι) :
    IsStrictCalibrationMinimizer N cs ce j iStar ↔
      ∀ i : ι, i ≠ iStar →
        calibrationObjective N cs ce iStar j < calibrationObjective N cs ce i j :=
  Iff.rfl

/-- On any nonempty finite candidate set, `calibrationObjective` attains a global minimum. -/
theorem exists_isMinOn_calibrationObjective {ι : Type*} [Finite ι] [Nonempty ι] {np : ℕ} (N : ℝ)
    (cs : ι → Fin np → ℝ) (ce : ExperimentalSensor → Fin np → ℝ) (j : ExperimentalSensor) :
    ∃ iStar : ι, IsMinOn (fun i ↦ calibrationObjective N cs ce i j) Set.univ iStar := by
  cases nonempty_fintype ι
  obtain ⟨iStar, _, hmin⟩ :=
    Finset.exists_min_image Finset.univ (fun i ↦ calibrationObjective N cs ce i j)
      Finset.univ_nonempty
  exact ⟨iStar, fun i _ ↦ hmin i (Finset.mem_univ i)⟩

/-- Existence of an optimal diffusion index in `Fin 6` minimizing `calibrationMSE` for any sensor
modality `j` (in particular `.mox` and `.pid`). -/
theorem exists_optimal_calibrationKappa (cs : Fin 6 → Fin numCollocationPoints → ℝ)
    (ce : ExperimentalSensor → Fin numCollocationPoints → ℝ) (j : ExperimentalSensor) :
    ∃ iStar : Fin 6, IsMinOn (fun i ↦ calibrationMSE cs ce i j) Set.univ iStar :=
  exists_isMinOn_calibrationObjective (numCollocationPoints : ℝ) cs ce j

/-- A strict calibration minimizer is a global minimizer on `Set.univ`. -/
theorem IsStrictCalibrationMinimizer.isMinOn {ι : Type*} {np : ℕ} {N : ℝ} {cs : ι → Fin np → ℝ}
    {ce : ExperimentalSensor → Fin np → ℝ} {j : ExperimentalSensor} {iStar : ι}
    (h : IsStrictCalibrationMinimizer N cs ce j iStar) :
    IsMinOn (fun i ↦ calibrationObjective N cs ce i j) Set.univ iStar := by
  intro i _
  classical
  by_cases hi : i = iStar
  · subst hi
    exact le_rfl
  · exact (h i hi).le

/-- Uniqueness criterion: if `iStar` strictly dominates every other candidate, then any global
minimizer of `calibrationObjective` equals `iStar`. -/
theorem IsStrictCalibrationMinimizer.eq_of_isMinOn {ι : Type*} {np : ℕ} {N : ℝ}
    {cs : ι → Fin np → ℝ} {ce : ExperimentalSensor → Fin np → ℝ} {j : ExperimentalSensor}
    {iStar i : ι} (h : IsStrictCalibrationMinimizer N cs ce j iStar)
    (hmin : IsMinOn (fun k ↦ calibrationObjective N cs ce k j) Set.univ i) : i = iStar := by
  by_contra hne
  have hlt : calibrationObjective N cs ce iStar j < calibrationObjective N cs ce i j := h i hne
  have hle : calibrationObjective N cs ce i j ≤ calibrationObjective N cs ce iStar j :=
    hmin (Set.mem_univ iStar)
  linarith

/-- A strict calibration minimizer is the unique global minimizer on `Set.univ`. -/
theorem IsStrictCalibrationMinimizer.existsUnique_isMinOn {ι : Type*} {np : ℕ} {N : ℝ}
    {cs : ι → Fin np → ℝ} {ce : ExperimentalSensor → Fin np → ℝ} {j : ExperimentalSensor}
    {iStar : ι} (h : IsStrictCalibrationMinimizer N cs ce j iStar) :
    ∃! i : ι, IsMinOn (fun k ↦ calibrationObjective N cs ce k j) Set.univ i :=
  ⟨iStar, h.isMinOn, fun _ hmin ↦ h.eq_of_isMinOn hmin⟩

/-- Steady three-dimensional slender Gaussian plume concentration field in
`EuclideanSpace ℝ (Fin 3)` generated by a continuous point source at `xSource` in streamwise wind
speed `windSpeed` with turbulent/effective diffusivity `kappa` and emission scale `sourceScale`. -/
def gaussianPlumeField (xSource : EuclideanSpace ℝ (Fin 3)) (sourceScale windSpeed kappa : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (sourceScale * windSpeed / (kappa * (x 0 - xSource 0))) *
    Real.exp (-(windSpeed * ((x 1 - xSource 1) ^ 2 + (x 2 - xSource 2) ^ 2)) /
      (4 * kappa * (x 0 - xSource 0)))

/-- Definitional unfolding of `gaussianPlumeField`. -/
theorem gaussianPlumeField_def (xSource : EuclideanSpace ℝ (Fin 3))
    (sourceScale windSpeed kappa : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    gaussianPlumeField xSource sourceScale windSpeed kappa x =
      (sourceScale * windSpeed / (kappa * (x 0 - xSource 0))) *
        Real.exp (-(windSpeed * ((x 1 - xSource 1) ^ 2 + (x 2 - xSource 2) ^ 2)) /
          (4 * kappa * (x 0 - xSource 0))) := by
  rfl

/-- Simulated concentration profiles `cs : Fin 6 → Fin 11 → ℝ` obtained by sampling the steady
three-dimensional Gaussian plume of an upstream source at `[0, 0.18, 0.27]` along the 3D
`collocationPoint` segment for each candidate diffusivity `calibrationKappa i`. -/
def plumeCalibrationProfile (i : Fin 6) (l : Fin numCollocationPoints) : ℝ :=
  gaussianPlumeField (WithLp.toLp 2 ![0, 18 / 100, 27 / 100]) (1 / 100) windTunnelInletSpeed
    (calibrationKappa i) (collocationPoint l)

/-- Definitional unfolding of `plumeCalibrationProfile`. -/
theorem plumeCalibrationProfile_def (i : Fin 6) (l : Fin numCollocationPoints) :
    plumeCalibrationProfile i l =
      gaussianPlumeField (WithLp.toLp 2 ![0, 18 / 100, 27 / 100]) (1 / 100) windTunnelInletSpeed
        (calibrationKappa i) (collocationPoint l) := by
  rfl

/-- Along the collocation sampling axis (`y = 0.18`, `z = 0.27`), the transverse Gaussian factor
equals `1`, so `plumeCalibrationProfile` reduces to inverse-diffusivity streamwise decay. -/
theorem plumeCalibrationProfile_eq (i : Fin 6) (l : Fin numCollocationPoints) :
    plumeCalibrationProfile i l =
      windTunnelInletSpeed / (100 * calibrationKappa i * collocationPoint l 0) := by
  rw [plumeCalibrationProfile_def, gaussianPlumeField_def]
  have hx0 : (WithLp.toLp 2 ![0, 18 / 100, 27 / 100] : EuclideanSpace ℝ (Fin 3)) 0 = 0 := rfl
  have hx1 : (WithLp.toLp 2 ![0, 18 / 100, 27 / 100] : EuclideanSpace ℝ (Fin 3)) 1 = 18 / 100 :=
    rfl
  have hx2 : (WithLp.toLp 2 ![0, 18 / 100, 27 / 100] : EuclideanSpace ℝ (Fin 3)) 2 = 27 / 100 :=
    rfl
  rw [hx0, hx1, hx2, collocationPoint_coord_one, collocationPoint_coord_two, sub_zero, sub_self,
    sub_self]
  have hexp :
      -(windTunnelInletSpeed * ((0 : ℝ) ^ 2 + (0 : ℝ) ^ 2)) /
          (4 * calibrationKappa i * collocationPoint l 0) = 0 := by
    ring
  rw [hexp, Real.exp_zero, mul_one]
  ring

/-- Every entry of `plumeCalibrationProfile` is strictly positive. -/
theorem plumeCalibrationProfile_pos (i : Fin 6) (l : Fin numCollocationPoints) :
    0 < plumeCalibrationProfile i l := by
  rw [plumeCalibrationProfile_eq]
  have h1 : 0 < windTunnelInletSpeed := windTunnelInletSpeed_pos
  have h2 : 0 < calibrationKappa i := calibrationKappa_pos i
  have h3 : 0 < collocationPoint l 0 := collocationPoint_coord_zero_pos l
  positivity

/-- The six simulated diffusion profiles in `plumeCalibrationProfile` are pairwise distinct. -/
theorem plumeCalibrationProfile_injective : Function.Injective plumeCalibrationProfile := by
  intro i j hij
  have h0 := congrFun hij 0
  rw [plumeCalibrationProfile_eq, plumeCalibrationProfile_eq, collocationPoint_coord_zero] at h0
  simp only [Fin.val_zero, Nat.cast_zero, mul_zero, add_zero] at h0
  have hki : calibrationKappa i ≠ 0 := calibrationKappa_ne_zero i
  have hkj : calibrationKappa j ≠ 0 := calibrationKappa_ne_zero j
  rw [windTunnelInletSpeed_def] at h0
  have heq : calibrationKappa i = calibrationKappa j := by
    field_simp [hki, hkj] at h0
    linarith
  exact calibrationKappa_injective heq

/-- Uniform positive lower bound on the calibrated reference profile `plumeCalibrationProfile 3`
across all eleven collocation points. -/
private theorem plumeCalibrationProfile_three_lower_bound (l : Fin numCollocationPoints) :
    20 / 29 ≤ plumeCalibrationProfile 3 l := by
  rw [plumeCalibrationProfile_eq, calibrationKappa_three, windTunnelInletSpeed_def]
  have hxpos : 0 < collocationPoint l 0 := collocationPoint_coord_zero_pos l
  have hxle : collocationPoint l 0 ≤ 174 / 100 := (collocationPoint_coord_zero_bounds l).2
  have hrew : (6 : ℝ) / 5 / (100 * (1 / 100) * collocationPoint l 0) =
      (6 / 5) / collocationPoint l 0 := by ring
  rw [hrew, le_div_iff₀ hxpos]
  linarith

/-- Pointwise separation between any off-optimal profile `plumeCalibrationProfile i` (`i ≠ 3`) and
`plumeCalibrationProfile 3`. -/
private theorem plumeCalibrationProfile_sep_of_ne_three {i : Fin 6} (hi : i ≠ 3)
    (l : Fin numCollocationPoints) :
    18 / 29 ≤ |plumeCalibrationProfile i l - plumeCalibrationProfile 3 l| := by
  have h3 : 20 / 29 ≤ plumeCalibrationProfile 3 l := plumeCalibrationProfile_three_lower_bound l
  have hscale :
      plumeCalibrationProfile i l =
        ((1 / 100) / calibrationKappa i) * plumeCalibrationProfile 3 l := by
    rw [plumeCalibrationProfile_eq, plumeCalibrationProfile_eq, calibrationKappa_three]
    have hki : calibrationKappa i ≠ 0 := calibrationKappa_ne_zero i
    have hx0 : collocationPoint l 0 ≠ 0 := (collocationPoint_coord_zero_pos l).ne'
    field_simp [hki, hx0]
  rw [hscale]
  fin_cases i
  · dsimp only
    rw [Fin.zero_eta, calibrationKappa_zero]
    have hpos : 0 ≤ ((1 / 100) / (1 / 100000 : ℝ)) * plumeCalibrationProfile 3 l -
        plumeCalibrationProfile 3 l := by linarith
    rw [abs_of_nonneg hpos]
    linarith
  · dsimp only
    rw [Fin.mk_one, calibrationKappa_one]
    have hpos : 0 ≤ ((1 / 100) / (1 / 10000 : ℝ)) * plumeCalibrationProfile 3 l -
        plumeCalibrationProfile 3 l := by linarith
    rw [abs_of_nonneg hpos]
    linarith
  · dsimp only
    change 18 / 29 ≤
      |((1 / 100) / calibrationKappa 2) * plumeCalibrationProfile 3 l -
        plumeCalibrationProfile 3 l|
    rw [calibrationKappa_two]
    have hpos : 0 ≤ ((1 / 100) / (1 / 1000 : ℝ)) * plumeCalibrationProfile 3 l -
        plumeCalibrationProfile 3 l := by linarith
    rw [abs_of_nonneg hpos]
    linarith
  · exact False.elim (hi rfl)
  · dsimp only
    change 18 / 29 ≤
      |((1 / 100) / calibrationKappa 4) * plumeCalibrationProfile 3 l -
        plumeCalibrationProfile 3 l|
    rw [calibrationKappa_four]
    have hneg : ((1 / 100) / (1 / 10 : ℝ)) * plumeCalibrationProfile 3 l -
        plumeCalibrationProfile 3 l ≤ 0 := by linarith
    rw [abs_of_nonpos hneg]
    linarith
  · dsimp only
    change 18 / 29 ≤
      |((1 / 100) / calibrationKappa 5) * plumeCalibrationProfile 3 l -
        plumeCalibrationProfile 3 l|
    rw [calibrationKappa_five]
    have hneg : ((1 / 100) / (1 : ℝ)) * plumeCalibrationProfile 3 l -
        plumeCalibrationProfile 3 l ≤ 0 := by linarith
    rw [abs_of_nonpos hneg]
    linarith

/-- Non-degenerate physical calibration witness: there exist six pairwise distinct positive
simulated diffusion profiles (sampled from the steady 3D Gaussian plume along `collocationPoint`)
and distinct positive MOX and PID experimental sensor profiles with positive measurement residuals
such that both `piMox` and `piPid` attain their strict unique global minimum at index `3`
($\kappa_3 = 10^{-2}$). -/
theorem exists_consistent_mox_pid_calibration_witness :
    ∃ (cs : Fin 6 → Fin numCollocationPoints → ℝ)
      (ce : ExperimentalSensor → Fin numCollocationPoints → ℝ),
      Function.Injective cs ∧
      (∀ i l, 0 < cs i l) ∧
      (∀ j l, 0 < ce j l) ∧
      ce .mox ≠ ce .pid ∧
      0 < piMox cs ce 3 ∧
      0 < piPid cs ce 3 ∧
      calibrationKappa 3 = (10 : ℝ) ^ (-2 : ℤ) ∧
      (∀ i : Fin 6, i ≠ 3 → piMox cs ce 3 < piMox cs ce i) ∧
      (∀ i : Fin 6, i ≠ 3 → piPid cs ce 3 < piPid cs ce i) ∧
      (∃! iStar : Fin 6, IsMinOn (piMox cs ce) Set.univ iStar) ∧
      (∃! iStar : Fin 6, IsMinOn (piPid cs ce) Set.univ iStar) := by
  let cs : Fin 6 → Fin numCollocationPoints → ℝ := plumeCalibrationProfile
  let ce : ExperimentalSensor → Fin numCollocationPoints → ℝ := fun j l ↦
    match j with
    | .mox => plumeCalibrationProfile 3 l + 1 / 20
    | .pid => plumeCalibrationProfile 3 l + 1 / 10
  have hdom : ∀ j : ExperimentalSensor, IsStrictCalibrationMinimizer (numCollocationPoints : ℝ)
      cs ce j 3 := by
    intro j i hi
    rw [calibrationObjective_def, calibrationObjective_def]
    have hN : (0 : ℝ) < 1 / (numCollocationPoints : ℝ) := by
      change (0 : ℝ) < 1 / 11
      norm_num
    refine mul_lt_mul_of_pos_left ?_ hN
    refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun l _ ↦ ?_
    have hsep : 18 / 29 ≤ |cs i l - cs 3 l| := plumeCalibrationProfile_sep_of_ne_three hi l
    have herr : |cs 3 l - ce j l| ≤ 1 / 10 := by
      cases j
      · change |plumeCalibrationProfile 3 l - (plumeCalibrationProfile 3 l + 1 / 20)| ≤ 1 / 10
        norm_num
      · change |plumeCalibrationProfile 3 l - (plumeCalibrationProfile 3 l + 1 / 10)| ≤ 1 / 10
        norm_num
    have htri : |cs i l - cs 3 l| ≤ |cs i l - ce j l| + |cs 3 l - ce j l| := by
      have heq : cs i l - cs 3 l = (cs i l - ce j l) + (ce j l - cs 3 l) := by ring
      rw [heq, abs_sub_comm (cs 3 l) (ce j l)]
      exact abs_add_le _ _
    have hlt_abs : |cs 3 l - ce j l| < |cs i l - ce j l| := by linarith
    exact sq_lt_sq.mpr hlt_abs
  refine ⟨cs, ce, plumeCalibrationProfile_injective, plumeCalibrationProfile_pos, ?_, ?_, ?_, ?_,
    calibrationKappa_three_eq_zpow, ?_, ?_, ?_, ?_⟩
  · intro j l
    have h3 : 0 < plumeCalibrationProfile 3 l := plumeCalibrationProfile_pos 3 l
    cases j <;> dsimp [ce] <;> linarith
  · intro h_eq
    have h0 := congrFun h_eq 0
    dsimp [ce] at h0
    linarith
  · rw [piMox_def, calibrationMSE_def, calibrationObjective_def]
    have h11 : (0 : ℝ) < 1 / (numCollocationPoints : ℝ) := by
      change (0 : ℝ) < 1 / 11
      norm_num
    have hsum : (0 : ℝ) < ∑ l : Fin numCollocationPoints, (cs 3 l - ce .mox l) ^ 2 := by
      refine Finset.sum_pos (fun l _ ↦ ?_) Finset.univ_nonempty
      change 0 < (plumeCalibrationProfile 3 l - (plumeCalibrationProfile 3 l + 1 / 20)) ^ 2
      norm_num
    exact mul_pos h11 hsum
  · rw [piPid_def, calibrationMSE_def, calibrationObjective_def]
    have h11 : (0 : ℝ) < 1 / (numCollocationPoints : ℝ) := by
      change (0 : ℝ) < 1 / 11
      norm_num
    have hsum : (0 : ℝ) < ∑ l : Fin numCollocationPoints, (cs 3 l - ce .pid l) ^ 2 := by
      refine Finset.sum_pos (fun l _ ↦ ?_) Finset.univ_nonempty
      change 0 < (plumeCalibrationProfile 3 l - (plumeCalibrationProfile 3 l + 1 / 10)) ^ 2
      norm_num
    exact mul_pos h11 hsum
  · intro i hi
    exact hdom .mox i hi
  · intro i hi
    exact hdom .pid i hi
  · exact (hdom .mox).existsUnique_isMinOn
  · exact (hdom .pid).existsUnique_isMinOn

end Papers.arxiv_2603_12969

end
