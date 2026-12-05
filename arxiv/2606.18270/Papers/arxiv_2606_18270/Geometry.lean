module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taha El Hajji, Lars Sjöberg,
   "Electromagnetic Characterization of Magnetic Ring: Case of Circular Cross-Section Shape",
   arXiv:2606.18270 (v1), https://arxiv.org/abs/2606.18270. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic

/-!
# Toroidal Ring Geometry, Material Parameters, and Winding Configuration

Formalizes the geometry, complex permeability, electrical conductivity, winding turns,
wave number relation `k^2 = -j ω μ_c σ`, and operational constraints of a toroidal magnetic
ring with circular cross-section from Sections 2, 3, and 4.2 of `arXiv:2606.18270v1`.

## Main declarations

* `Papers.arxiv_2606_18270.ToroidalCore`: circular-cross-section toroidal magnetic core
  with inner/outer diameters, complex magnetic permeability `μ_c`, and conductivity `σ`.
* `Papers.arxiv_2606_18270.ToroidalCore.crossRadius`, `crossDiam`, `meanDiam`,
  `crossArea`, `meanPathLength`, `torusVolume`: derived geometric invariants.
* `Papers.arxiv_2606_18270.ToroidalCore.HasUniformBoundaryAspect`,
  `ToroidalCore.HasSlenderCrossSection`: operational constraints `OD / ID ≤ 1.2` and
  `D_m > 10 d`, with exact equivalence `OD / ID ≤ 1.2 ↔ 22 * a ≤ D_m`.
* `Papers.arxiv_2606_18270.complexPermeability`, `polarPermeability`,
  `waveNumberSq`, `canonicalWaveNumber`, `canonicalWaveNumber_sq`: complex permeability
  and wave number `k^2 = -j ω μ_c σ`.
* `Papers.arxiv_2606_18270.ToroidalWinding`, `compliantCoreWitness`,
  `simulationCoreWitness`, `simulationWindingWitness`: canonical domain witnesses.

## Source correspondence

* `main.tex`:
  * Section 2 (Nomenclature, L52-L83), Section 3.1-3.2 (L85-L124, Figs. 1-3):
    `ToroidalCore`, `ToroidalWinding`, `crossRadius`, `crossDiam`, `meanDiam`,
    `crossArea`, `meanPathLength`, `complexPermeability`, `polarPermeability`.
  * Section 4.2 (Assumptions and Operational Constraints, L152-L160):
    `HasUniformBoundaryAspect`, `HasSlenderCrossSection`,
    `hasSlenderCrossSection_of_hasUniformBoundaryAspect`.
  * Section 4.3 (Eq. 186, L184-L188): `waveNumberSq`, `canonicalWaveNumber`.
  * Section 6 (Table 2, L331-L354): `simulationCoreWitness`, `simulationWindingWitness`.

## Formalization Notes

None for the geometric and material definitions in Sections 2-4.2. Note that the numerical
parameters in Table 2 (`a = 2.5 mm`, `D_m = 50 mm`) yield `D_m = 10 d` and `OD / ID = 11 / 9`,
sitting slightly outside the heuristic `D_m > 10 d` and `OD / ID ≤ 1.2` bounds of Section 4.2;
`compliantCoreWitness` (`a = 2 mm`, `D_m = 50 mm`) satisfies all operational bounds strictly.
-/

public section

noncomputable section

namespace Papers.arxiv_2606_18270

open Complex Real

/-- A toroidal magnetic ring core with circular cross-section, uniform complex magnetic
permeability `μ_c`, and constant positive electrical conductivity `σ`. -/
@[ext]
structure ToroidalCore where
  /-- Inner diameter `ID` of the toroidal ring [m]. -/
  innerDiam : ℝ
  /-- Outer diameter `OD` of the toroidal ring [m]. -/
  outerDiam : ℝ
  /-- Complex magnetic permeability `μ_c = μ' - j μ''` [H/m]. -/
  permeability : ℂ
  /-- Constant electrical conductivity `σ` of the core material [S/m]. -/
  conductivity : ℝ
  /-- Positivity of the inner diameter `ID > 0`. -/
  innerDiam_pos : 0 < innerDiam
  /-- Strict annulus condition `ID < OD`. -/
  innerDiam_lt_outerDiam : innerDiam < outerDiam
  /-- Positivity of the electrical conductivity `σ > 0`. -/
  conductivity_pos : 0 < conductivity

namespace ToroidalCore

/-- Circular cross-section radius `a = (OD - ID) / 4` [m]. -/
def crossRadius (c : ToroidalCore) : ℝ := (c.outerDiam - c.innerDiam) / 4

/-- Circular cross-section diameter `d = 2 a = (OD - ID) / 2` [m]. -/
def crossDiam (c : ToroidalCore) : ℝ := 2 * c.crossRadius

/-- Mean diameter of the toroidal ring `D_m = (OD + ID) / 2` [m]. -/
def meanDiam (c : ToroidalCore) : ℝ := (c.outerDiam + c.innerDiam) / 2

/-- Cross-sectional area `A = π a^2` [m^2]. -/
def crossArea (c : ToroidalCore) : ℝ := Real.pi * c.crossRadius ^ 2

/-- Mean magnetic path length `l_m = π D_m` [m]. -/
def meanPathLength (c : ToroidalCore) : ℝ := Real.pi * c.meanDiam

/-- Toroidal core volume `V = A * l_m = π^2 a^2 D_m` [m^3]. -/
def torusVolume (c : ToroidalCore) : ℝ := c.crossArea * c.meanPathLength

/-- Real part `μ' = Re(μ_c)` of the complex permeability [H/m]. -/
def muReal (c : ToroidalCore) : ℝ := c.permeability.re

/-- Imaginary loss part `μ'' = -Im(μ_c)` in `μ_c = μ' - j μ''` [H/m]. -/
def muLoss (c : ToroidalCore) : ℝ := -c.permeability.im

lemma crossRadius_def (c : ToroidalCore) :
    c.crossRadius = (c.outerDiam - c.innerDiam) / 4 := by rfl

lemma crossDiam_def (c : ToroidalCore) :
    c.crossDiam = 2 * c.crossRadius := by rfl

lemma meanDiam_def (c : ToroidalCore) :
    c.meanDiam = (c.outerDiam + c.innerDiam) / 2 := by rfl

lemma crossArea_def (c : ToroidalCore) :
    c.crossArea = Real.pi * c.crossRadius ^ 2 := by rfl

lemma meanPathLength_def (c : ToroidalCore) :
    c.meanPathLength = Real.pi * c.meanDiam := by rfl

lemma torusVolume_def (c : ToroidalCore) :
    c.torusVolume = c.crossArea * c.meanPathLength := by rfl

lemma muReal_def (c : ToroidalCore) : c.muReal = c.permeability.re := by rfl

lemma muLoss_def (c : ToroidalCore) : c.muLoss = -c.permeability.im := by rfl

/-- Complex permeability reconstructs from `muReal` and `muLoss` as `μ' - j μ''`. -/
theorem permeability_eq_muReal_sub_I_mul_muLoss (c : ToroidalCore) :
    c.permeability = (c.muReal : ℂ) - Complex.I * (c.muLoss : ℂ) := by
  apply Complex.ext <;> simp [muReal, muLoss]

/-- Positivity of the outer diameter `OD > 0`. -/
theorem outerDiam_pos (c : ToroidalCore) : 0 < c.outerDiam :=
  c.innerDiam_pos.trans c.innerDiam_lt_outerDiam

/-- Positivity of the circular cross-section radius `a > 0`. -/
theorem crossRadius_pos (c : ToroidalCore) : 0 < c.crossRadius := by
  rw [crossRadius_def]
  linarith [c.innerDiam_lt_outerDiam]

/-- Positivity of the circular cross-section diameter `d > 0`. -/
theorem crossDiam_pos (c : ToroidalCore) : 0 < c.crossDiam := by
  rw [crossDiam_def]
  exact mul_pos zero_lt_two c.crossRadius_pos

/-- Positivity of the mean diameter `D_m > 0`. -/
theorem meanDiam_pos (c : ToroidalCore) : 0 < c.meanDiam := by
  rw [meanDiam_def]
  linarith [c.innerDiam_pos, c.outerDiam_pos]

/-- Positivity of the cross-sectional area `A > 0`. -/
theorem crossArea_pos (c : ToroidalCore) : 0 < c.crossArea := by
  rw [crossArea_def]
  exact mul_pos Real.pi_pos (sq_pos_of_pos c.crossRadius_pos)

/-- Positivity of the mean magnetic path length `l_m > 0`. -/
theorem meanPathLength_pos (c : ToroidalCore) : 0 < c.meanPathLength := by
  rw [meanPathLength_def]
  exact mul_pos Real.pi_pos c.meanDiam_pos

/-- Positivity of the toroidal volume `V > 0`. -/
theorem torusVolume_pos (c : ToroidalCore) : 0 < c.torusVolume := by
  rw [torusVolume_def]
  exact mul_pos c.crossArea_pos c.meanPathLength_pos

/-- Reconstruction of `OD` as `D_m + 2 a`. -/
theorem outerDiam_eq_meanDiam_add (c : ToroidalCore) :
    c.outerDiam = c.meanDiam + 2 * c.crossRadius := by
  rw [meanDiam_def, crossRadius_def]; ring

/-- Reconstruction of `ID` as `D_m - 2 a`. -/
theorem innerDiam_eq_meanDiam_sub (c : ToroidalCore) :
    c.innerDiam = c.meanDiam - 2 * c.crossRadius := by
  rw [meanDiam_def, crossRadius_def]; ring

/-- Cross-section diameter `d = (OD - ID) / 2`. -/
theorem crossDiam_eq_sub_div_two (c : ToroidalCore) :
    c.crossDiam = (c.outerDiam - c.innerDiam) / 2 := by
  rw [crossDiam_def, crossRadius_def]; ring

/-- First geometric operational constraint from Section 4.2: `OD / ID ≤ 1.2`. -/
def HasUniformBoundaryAspect (c : ToroidalCore) : Prop :=
  c.outerDiam / c.innerDiam ≤ (6 : ℝ) / 5

/-- Second geometric operational constraint from Section 4.2: `D_m > 10 d`. -/
def HasSlenderCrossSection (c : ToroidalCore) : Prop :=
  10 * c.crossDiam < c.meanDiam

lemma hasUniformBoundaryAspect_def (c : ToroidalCore) :
    c.HasUniformBoundaryAspect ↔ c.outerDiam / c.innerDiam ≤ (6 : ℝ) / 5 := Iff.rfl

lemma hasSlenderCrossSection_def (c : ToroidalCore) :
    c.HasSlenderCrossSection ↔ 10 * c.crossDiam < c.meanDiam := Iff.rfl

/-- Exact equivalence `OD / ID ≤ 1.2 ↔ 22 a ≤ D_m`. -/
theorem hasUniformBoundaryAspect_iff (c : ToroidalCore) :
    c.HasUniformBoundaryAspect ↔ 22 * c.crossRadius ≤ c.meanDiam := by
  rw [hasUniformBoundaryAspect_def, div_le_iff₀ c.innerDiam_pos,
    c.outerDiam_eq_meanDiam_add, c.innerDiam_eq_meanDiam_sub]
  constructor <;> intro h <;> linarith

/-- Equivalence `D_m > 10 d ↔ 20 a < D_m`. -/
theorem hasSlenderCrossSection_iff (c : ToroidalCore) :
    c.HasSlenderCrossSection ↔ 20 * c.crossRadius < c.meanDiam := by
  rw [hasSlenderCrossSection_def, crossDiam_def]
  constructor <;> intro h <;> linarith

/-- The constraint `OD / ID ≤ 1.2` automatically implies `D_m > 10 d`. -/
theorem hasSlenderCrossSection_of_hasUniformBoundaryAspect (c : ToroidalCore)
    (h : c.HasUniformBoundaryAspect) : c.HasSlenderCrossSection := by
  rw [c.hasSlenderCrossSection_iff]
  have h22 := (c.hasUniformBoundaryAspect_iff).mp h
  linarith [c.crossRadius_pos]

end ToroidalCore

/-- Complex permeability `μ_c = μ' - j μ''` from real and loss components. -/
def complexPermeability (μ' μ'' : ℝ) : ℂ := (μ' : ℂ) - Complex.I * (μ'' : ℂ)

lemma complexPermeability_def (μ' μ'' : ℝ) :
    complexPermeability μ' μ'' = (μ' : ℂ) - Complex.I * (μ'' : ℂ) := by rfl

@[simp] lemma complexPermeability_re (μ' μ'' : ℝ) :
    (complexPermeability μ' μ'').re = μ' := by
  simp [complexPermeability]

@[simp] lemma complexPermeability_im (μ' μ'' : ℝ) :
    (complexPermeability μ' μ'').im = -μ'' := by
  simp [complexPermeability]

/-- Polar complex permeability `μ_c = |μ_c| e^{-j θ}` with hysteresis loss angle `θ`. -/
def polarPermeability (mag θ : ℝ) : ℂ := (mag : ℂ) * Complex.exp (-Complex.I * (θ : ℂ))

lemma polarPermeability_def (mag θ : ℝ) :
    polarPermeability mag θ = (mag : ℂ) * Complex.exp (-Complex.I * (θ : ℂ)) := by rfl

/-- Rectangular decomposition `|μ_c| e^{-j θ} = |μ_c| cos θ - j |μ_c| sin θ`. -/
theorem polarPermeability_eq_complexPermeability (mag θ : ℝ) :
    polarPermeability mag θ = complexPermeability (mag * Real.cos θ) (mag * Real.sin θ) := by
  rw [polarPermeability_def, complexPermeability_def]
  have hexp : Complex.exp (-Complex.I * (θ : ℂ)) =
      (Real.cos θ : ℂ) - Complex.I * (Real.sin θ : ℂ) := by
    rw [show -Complex.I * (θ : ℂ) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I]
    simp only [Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg, Complex.ofReal_cos,
      Complex.ofReal_sin]
    ring
  rw [hexp]
  push_cast
  ring

/-- Squared complex wave number `k^2 = -j ω μ_c σ` inside the conductive core (Eq. 186). -/
def waveNumberSq (ω : ℝ) (μ : ℂ) (σ : ℝ) : ℂ :=
  -Complex.I * (ω : ℂ) * μ * (σ : ℂ)

lemma waveNumberSq_def (ω : ℝ) (μ : ℂ) (σ : ℝ) :
    waveNumberSq ω μ σ = -Complex.I * (ω : ℂ) * μ * (σ : ℂ) := by rfl

/-- Explicit real and imaginary parts of `k^2 = -j ω (μ' - j μ'') σ`. -/
theorem waveNumberSq_re_im (ω : ℝ) (μ : ℂ) (σ : ℝ) :
    (waveNumberSq ω μ σ).re = ω * μ.im * σ ∧
      (waveNumberSq ω μ σ).im = -ω * μ.re * σ := by
  simp only [waveNumberSq, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
    Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
  constructor <;> ring

/-- When `ω > 0`, `σ > 0`, and `μ' > 0`, `Im(k^2) = -ω μ' σ < 0`. -/
theorem waveNumberSq_im_neg {ω : ℝ} {μ : ℂ} {σ : ℝ}
    (hω : 0 < ω) (hμ : 0 < μ.re) (hσ : 0 < σ) :
    (waveNumberSq ω μ σ).im < 0 := by
  rw [(waveNumberSq_re_im ω μ σ).2]
  nlinarith [mul_pos hω hμ]

/-- Every complex number `z : ℂ` admits an explicit square root `w` with `w^2 = z` and
nonnegative real part `0 ≤ w.re` (strictly positive whenever `z ∉ (-∞, 0]`). -/
def canonicalComplexSqrt (z : ℂ) : ℂ :=
  ⟨Real.sqrt ((‖z‖ + z.re) / 2),
    (if 0 ≤ z.im then (1 : ℝ) else -1) * Real.sqrt ((‖z‖ - z.re) / 2)⟩

lemma canonicalComplexSqrt_def (z : ℂ) :
    canonicalComplexSqrt z =
      ⟨Real.sqrt ((‖z‖ + z.re) / 2),
        (if 0 ≤ z.im then (1 : ℝ) else -1) * Real.sqrt ((‖z‖ - z.re) / 2)⟩ := by rfl

/-- Nonnegativity of `Re(canonicalComplexSqrt z)`. -/
theorem canonicalComplexSqrt_re_nonneg (z : ℂ) : 0 ≤ (canonicalComplexSqrt z).re :=
  Real.sqrt_nonneg _

/-- Squaring property `(canonicalComplexSqrt z)^2 = z` for every `z : ℂ`. -/
theorem canonicalComplexSqrt_sq (z : ℂ) : canonicalComplexSqrt z ^ 2 = z := by
  have habs : |z.re| ≤ ‖z‖ := Complex.abs_re_le_norm z
  have hplus : 0 ≤ (‖z‖ + z.re) / 2 := by
    linarith [neg_abs_le z.re]
  have hminus : 0 ≤ (‖z‖ - z.re) / 2 := by
    linarith [le_abs_self z.re]
  have hnorm_sq : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    simpa [Complex.normSq_apply, sq] using (Complex.normSq_eq_norm_sq z).symm
  have hprod :
      Real.sqrt ((‖z‖ + z.re) / 2) * Real.sqrt ((‖z‖ - z.re) / 2) = |z.im| / 2 := by
    rw [← Real.sqrt_mul hplus]
    have hrad : ((‖z‖ + z.re) / 2) * ((‖z‖ - z.re) / 2) = (|z.im| / 2) ^ 2 := by
      rw [div_pow, sq_abs]
      nlinarith
    rw [hrad, Real.sqrt_sq (by positivity)]
  apply Complex.ext
  · simp only [sq, canonicalComplexSqrt, Complex.mul_re]
    rw [Real.mul_self_sqrt hplus]
    have hsign : (if 0 ≤ z.im then (1 : ℝ) else -1) ^ 2 = 1 := by
      split_ifs <;> norm_num
    calc
      (‖z‖ + z.re) / 2 -
          ((if 0 ≤ z.im then (1 : ℝ) else -1) * Real.sqrt ((‖z‖ - z.re) / 2)) *
            ((if 0 ≤ z.im then (1 : ℝ) else -1) * Real.sqrt ((‖z‖ - z.re) / 2))
          = (‖z‖ + z.re) / 2 -
              (if 0 ≤ z.im then (1 : ℝ) else -1) ^ 2 *
                (Real.sqrt ((‖z‖ - z.re) / 2) * Real.sqrt ((‖z‖ - z.re) / 2)) := by ring
      _ = (‖z‖ + z.re) / 2 - 1 * ((‖z‖ - z.re) / 2) := by
          rw [hsign, Real.mul_self_sqrt hminus]
      _ = z.re := by ring
  · simp only [sq, canonicalComplexSqrt, Complex.mul_im]
    calc
      Real.sqrt ((‖z‖ + z.re) / 2) *
            ((if 0 ≤ z.im then (1 : ℝ) else -1) * Real.sqrt ((‖z‖ - z.re) / 2)) +
          ((if 0 ≤ z.im then (1 : ℝ) else -1) * Real.sqrt ((‖z‖ - z.re) / 2)) *
            Real.sqrt ((‖z‖ + z.re) / 2)
          = 2 * (if 0 ≤ z.im then (1 : ℝ) else -1) *
              (Real.sqrt ((‖z‖ + z.re) / 2) * Real.sqrt ((‖z‖ - z.re) / 2)) := by ring
      _ = 2 * (if 0 ≤ z.im then (1 : ℝ) else -1) * (|z.im| / 2) := by rw [hprod]
      _ = z.im := by
          split_ifs with h
          · rw [abs_of_nonneg h]; ring
          · rw [abs_of_neg (not_le.mp h)]; ring

/-- Canonical complex wave number `k = √(-j ω μ_c σ)` inside the core (Section 2, L76). -/
def canonicalWaveNumber (ω : ℝ) (μ : ℂ) (σ : ℝ) : ℂ :=
  canonicalComplexSqrt (waveNumberSq ω μ σ)

lemma canonicalWaveNumber_def (ω : ℝ) (μ : ℂ) (σ : ℝ) :
    canonicalWaveNumber ω μ σ = canonicalComplexSqrt (waveNumberSq ω μ σ) := by rfl

/-- The canonical wave number satisfies `k^2 = -j ω μ_c σ`. -/
theorem canonicalWaveNumber_sq (ω : ℝ) (μ : ℂ) (σ : ℝ) :
    canonicalWaveNumber ω μ σ ^ 2 = waveNumberSq ω μ σ :=
  canonicalComplexSqrt_sq _

/-- For `ω > 0`, `σ > 0`, `μ' > 0`, `canonicalWaveNumber ω μ σ` lies in the open right
half-plane `0 < k.re` (hence in `Complex.slitPlane`). -/
theorem canonicalWaveNumber_re_pos {ω : ℝ} {μ : ℂ} {σ : ℝ}
    (hω : 0 < ω) (hμ : 0 < μ.re) (hσ : 0 < σ) :
    0 < (canonicalWaveNumber ω μ σ).re := by
  have him : (waveNumberSq ω μ σ).im < 0 := waveNumberSq_im_neg hω hμ hσ
  have hlt : -(waveNumberSq ω μ σ).re < ‖waveNumberSq ω μ σ‖ := by
    have hsq : ((waveNumberSq ω μ σ).re) ^ 2 < ‖waveNumberSq ω μ σ‖ ^ 2 := by
      have hns : ‖waveNumberSq ω μ σ‖ ^ 2 =
          (waveNumberSq ω μ σ).re ^ 2 + (waveNumberSq ω μ σ).im ^ 2 := by
        simpa [Complex.normSq_apply, sq] using
          (Complex.normSq_eq_norm_sq (waveNumberSq ω μ σ)).symm
      nlinarith [sq_pos_of_neg him]
    have habs : |(waveNumberSq ω μ σ).re| < ‖waveNumberSq ω μ σ‖ := by
      rw [← sq_lt_sq₀ (abs_nonneg _) (norm_nonneg _), sq_abs]
      exact hsq
    linarith [neg_le_abs (waveNumberSq ω μ σ).re]
  rw [canonicalWaveNumber_def, canonicalComplexSqrt_def]
  exact Real.sqrt_pos.mpr (by linarith)

/-- Primary and secondary winding parameters (Sections 2 and 3.2-3.3). -/
@[ext]
structure ToroidalWinding where
  /-- Number of primary winding turns `N_1`. -/
  turnsPrimary : ℕ
  /-- Number of secondary winding turns `N_2`. -/
  turnsSecondary : ℕ
  /-- Primary winding DC resistance `R_DC` [Ω]. -/
  dcResistance : ℝ
  /-- Residual leakage inductance `L_leak` [H]. -/
  leakageInductance : ℝ
  /-- Primary copper wire radius `r_w` [m]. -/
  wireRadius : ℝ
  /-- Skin depth in the primary winding wire `δ_w` [m]. -/
  wireSkinDepth : ℝ
  /-- At least one primary turn `N_1 ≥ 1`. -/
  turnsPrimary_pos : 0 < turnsPrimary
  /-- Positive DC resistance `R_DC > 0`. -/
  dcResistance_pos : 0 < dcResistance
  /-- Nonnegative leakage inductance `L_leak ≥ 0`. -/
  leakageInductance_nonneg : 0 ≤ leakageInductance
  /-- Positive wire radius `r_w > 0`. -/
  wireRadius_pos : 0 < wireRadius
  /-- Positive wire skin depth `δ_w > 0`. -/
  wireSkinDepth_pos : 0 < wireSkinDepth

namespace ToroidalWinding

/-- Dimensionless wire size factor `ξ = √2 r_w / δ_w` (Section 2, L79). -/
def wireSizeFactor (w : ToroidalWinding) : ℝ :=
  Real.sqrt 2 * w.wireRadius / w.wireSkinDepth

lemma wireSizeFactor_def (w : ToroidalWinding) :
    w.wireSizeFactor = Real.sqrt 2 * w.wireRadius / w.wireSkinDepth := by rfl

/-- Positivity `ξ > 0` of the dimensionless wire size factor. -/
theorem wireSizeFactor_pos (w : ToroidalWinding) : 0 < w.wireSizeFactor := by
  rw [wireSizeFactor_def]
  exact div_pos (mul_pos (Real.sqrt_pos.mpr zero_lt_two) w.wireRadius_pos) w.wireSkinDepth_pos

end ToroidalWinding

/-- Vacuum magnetic permeability `μ_0 = 4π × 10^-7` [H/m]. -/
def muZero : ℝ := 4 * Real.pi * (10 : ℝ) ^ (-7 : ℤ)

lemma muZero_def : muZero = 4 * Real.pi * (10 : ℝ) ^ (-7 : ℤ) := by rfl

/-- Positivity of `muZero`. -/
theorem muZero_pos : 0 < muZero := by
  rw [muZero_def]
  positivity

/-- Table 2 simulation core witness: `a = 2.5 mm`, `D_m = 50 mm`, `μ_r' = 500`, `θ = 0.1`,
`σ = 900 S/m`, satisfying `0 < μ'`, `0 < μ''`, and `0 < σ`. -/
def simulationCoreWitness : ToroidalCore where
  innerDiam := 45 / 1000
  outerDiam := 55 / 1000
  permeability := polarPermeability (500 * muZero / Real.cos (1 / 10)) (1 / 10)
  conductivity := 900
  innerDiam_pos := by norm_num
  innerDiam_lt_outerDiam := by norm_num
  conductivity_pos := by norm_num

/-- Table 2 core witness has `a = 2.5 mm` and `D_m = 50 mm` and `0 < μ'`, `0 < μ''`. -/
theorem simulationCoreWitness_props :
    simulationCoreWitness.crossRadius = 25 / 10000 ∧
      simulationCoreWitness.meanDiam = 50 / 1000 ∧
      0 < simulationCoreWitness.muReal ∧
      0 < simulationCoreWitness.muLoss := by
  have hcos : 0 < Real.cos (1 / 10 : ℝ) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_gt_three]⟩
  have hsin : 0 < Real.sin (1 / 10 : ℝ) :=
    Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.pi_gt_three])
  have hmu0 : 0 < muZero := muZero_pos
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [simulationCoreWitness, ToroidalCore.crossRadius]; norm_num
  · simp [simulationCoreWitness, ToroidalCore.meanDiam]; norm_num
  · have h : simulationCoreWitness.muReal = 500 * muZero := by
      simp only [simulationCoreWitness, ToroidalCore.muReal,
        polarPermeability_eq_complexPermeability, complexPermeability_re]
      field_simp [hcos.ne']
    rw [h]; positivity
  · have h : simulationCoreWitness.muLoss =
        500 * muZero * (Real.sin (1 / 10) / Real.cos (1 / 10)) := by
      simp only [simulationCoreWitness, ToroidalCore.muLoss,
        polarPermeability_eq_complexPermeability, complexPermeability_im, neg_neg]
      ring
    rw [h]
    exact mul_pos (by positivity) (div_pos hsin hcos)

/-- Strictly compliant core witness (`a = 2 mm`, `D_m = 50 mm`) satisfying both operational
constraints of Section 4.2 (`OD / ID ≤ 1.2` and `D_m > 10 d`) as well as `0 < μ'`, `0 < μ''`. -/
def compliantCoreWitness : ToroidalCore where
  innerDiam := 46 / 1000
  outerDiam := 54 / 1000
  permeability := complexPermeability (500 * muZero) (50 * muZero)
  conductivity := 900
  innerDiam_pos := by norm_num
  innerDiam_lt_outerDiam := by norm_num
  conductivity_pos := by norm_num

/-- `compliantCoreWitness` jointly satisfies `HasUniformBoundaryAspect`, `HasSlenderCrossSection`,
`0 < muReal`, `0 < muLoss`, and `0 < conductivity`. -/
theorem compliantCoreWitness_valid :
    compliantCoreWitness.HasUniformBoundaryAspect ∧
      compliantCoreWitness.HasSlenderCrossSection ∧
      0 < compliantCoreWitness.muReal ∧
      0 < compliantCoreWitness.muLoss ∧
      0 < compliantCoreWitness.conductivity := by
  have hmu0 : 0 < muZero := muZero_pos
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [ToroidalCore.HasUniformBoundaryAspect]; simp only [compliantCoreWitness]; norm_num
  · rw [ToroidalCore.HasSlenderCrossSection, ToroidalCore.crossDiam,
      ToroidalCore.crossRadius, ToroidalCore.meanDiam]
    simp only [compliantCoreWitness]; norm_num
  · simp only [compliantCoreWitness, ToroidalCore.muReal, complexPermeability_re]
    positivity
  · simp only [compliantCoreWitness, ToroidalCore.muLoss, complexPermeability_im, neg_neg]
    positivity
  · simp only [compliantCoreWitness]
    norm_num

/-- Concrete primary/secondary winding witness matching Table 2 (`N_1 = 60`). -/
def simulationWindingWitness : ToroidalWinding where
  turnsPrimary := 60
  turnsSecondary := 60
  dcResistance := 1 / 10
  leakageInductance := 1 / 1000000
  wireRadius := 5 / 10000
  wireSkinDepth := 1 / 1000
  turnsPrimary_pos := by norm_num
  dcResistance_pos := by norm_num
  leakageInductance_nonneg := by norm_num
  wireRadius_pos := by norm_num
  wireSkinDepth_pos := by norm_num

end Papers.arxiv_2606_18270
