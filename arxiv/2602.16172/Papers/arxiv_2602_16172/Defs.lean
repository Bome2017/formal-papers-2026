module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ran Zhang, Shunchang Su, Xue Ren, "Traveling waves for SIR model on two-dimensional lattice",
arXiv:2602.16172 (v1), https://arxiv.org/abs/2602.16172. Original paper copyright (c) 2026 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Two-Dimensional Lattice SIR Model, Traveling Wave System, and Characteristic Function

This module formalizes the foundational definitions and preliminary properties of the
two-dimensional integer-lattice SIR epidemic model with saturated incidence studied by
Ran Zhang, Shunchang Su, and Xue Ren (`arXiv:2602.16172v1`, Sections 1–2):

- **Discrete 2D Laplacian and lattice ODE systems**: the 4-neighbor discrete Laplacian
  `latticeLaplacian2D` on `ℤ × ℤ`, positive parameter bundles `SIRWaveParams`
  and `SIRFullParams` (with concrete intended-domain inhabitants
  `exampleSIRWaveParams` and `exampleSIRFullParams`), the saturated incidence
  rate `sirIncidence` with positivity, monotonicity, upper-bound, and Lipschitz estimates,
  and the lattice ODE predicates `IsLatticeSIRSolution` and `IsLatticeSISolution`.
- **Planar wave ansatz and profile delay-differential system**: the planar traveling-wave
  coordinate `waveCoord`, the 4-shift operator `waveShiftOp`, the wave profile
  differential system `IsWaveProfileSolution`, and the exact two-way equivalence between
  planar lattice solutions and wave profile solutions when `c ≠ 0`.
- **Equilibria, basic reproduction number, and traveling wave boundary conditions**: the
  disease-free susceptible density `SIRWaveParams.s0`, the basic reproduction number
  `SIRWaveParams.basicReprodNum`, the endemic equilibrium
  `(SIRWaveParams.sStar, SIRWaveParams.iStar)` together with existence and
  uniqueness of positive equilibria iff `1 < basicReprodNum`, and the full traveling wave
  predicate `IsTravelingWave`.
- **Linearized wave equation and characteristic function**: the lattice dispersion kernel
  `dispersionKernel`, its quadratic lower bound `lam ^ 2 ≤ dispersionKernel θ lam`, the
  characteristic function `charFunc`, its equivalence with exponential solutions of the
  linearized infected wave equation `IsLinearizedWaveISolution`, and its first and second
  derivatives with respect to the spatial decay rate `lam`.

## Main declarations

- `latticeLaplacian2D`, `SIRWaveParams`, `SIRFullParams`,
  `exampleSIRWaveParams`, `exampleSIRFullParams`.
- `sirIncidence`, `IsLatticeSIRSolution`, `IsLatticeSISolution`.
- `waveCoord`, `waveShiftOp`, `IsWaveProfileSolution`,
  `IsWaveProfileSolution.isLatticeSISolution`,
  `isLatticeSISolution_waveCoord_iff`.
- `SIRWaveParams.s0`, `SIRWaveParams.basicReprodNum`,
  `SIRWaveParams.iStar`, `SIRWaveParams.sStar`,
  `SIRWaveParams.endemic_equilibrium_iff`, `IsTravelingWave`.
- `dispersionKernel`, `charFunc`, `IsLinearizedWaveISolution`,
  `isLinearizedWaveISolution_exp_iff`, `hasDerivAt_charFunc`,
  `hasDerivAt_deriv_charFunc`.

## Source correspondence

Structured against `ZhangSuRen_Arxiv.tex` (`ll. 170–254`):
- `\label{Model}` (`ll. 172–190`): `latticeLaplacian2D`, `SIRWaveParams`,
  `SIRFullParams`, `sirIncidence`, `IsLatticeSIRSolution`,
  `IsLatticeSISolution`.
- `\label{dy2.1}` and `\label{WaveEqu}` (`ll. 201–218`): `waveCoord`,
  `waveShiftOp`, `IsWaveProfileSolution`,
  `IsWaveProfileSolution.isLatticeSISolution`,
  `isLatticeSISolution_waveCoord_iff`.
- `\label{bj1}`, and endemic equilibrium uniqueness (`ll. 224–232`):
  `SIRWaveParams.s0`, `SIRWaveParams.basicReprodNum`,
  `SIRWaveParams.sStar`, `SIRWaveParams.iStar`,
  `SIRWaveParams.endemic_equilibrium_iff`, `IsTravelingWave`.
- `\label{LinEqu}` and `\label{CharEqu}` (`ll. 233–252`): `dispersionKernel`,
  `charFunc`, `IsLinearizedWaveISolution`,
  `isLinearizedWaveISolution_exp_iff`, `hasDerivAt_charFunc`,
  `hasDerivAt_deriv_charFunc`.

## Formalization Notes

- Formalization note on unnumbered display line 249: the displayed formula for
  `∂Δ_c(λ) / ∂λ` retains a stray `- 4` inside the bracketed derivative of
  `e^{λ sin θ} + e^{-λ sin θ} + e^{λ cos θ} + e^{-λ cos θ} - 4`; lines 250–251 immediately use
  the genuine derivative without `- 4` (`∂Δ_c / ∂λ|_{(0, c)} = -c` and the exact second
  derivative), which `hasDerivAt_charFunc` proves directly from `charFunc`.
-/

@[expose] public section

open Filter Topology

namespace Papers.arxiv_2602_16172

/-! ### 1. Two-dimensional 4-neighbor discrete Laplacian -/

/-- The 4-neighbor discrete Laplacian on the two-dimensional integer lattice `ℤ × ℤ`, sending
`u` at `(i, j)` to `u(i + 1, j) + u(i - 1, j) + u(i, j + 1) + u(i, j - 1) - 4 u(i, j)`. -/
def latticeLaplacian2D (u : ℤ × ℤ → ℝ) (p : ℤ × ℤ) : ℝ :=
  u (p.1 + 1, p.2) + u (p.1 - 1, p.2) + u (p.1, p.2 + 1) + u (p.1, p.2 - 1) - 4 * u p

lemma latticeLaplacian2D_def (u : ℤ × ℤ → ℝ) :
    latticeLaplacian2D u = fun p ↦
      u (p.1 + 1, p.2) + u (p.1 - 1, p.2) + u (p.1, p.2 + 1) + u (p.1, p.2 - 1) - 4 * u p :=
  rfl

@[simp, grind =]
lemma latticeLaplacian2D_apply (u : ℤ × ℤ → ℝ) (p : ℤ × ℤ) :
    latticeLaplacian2D u p =
      u (p.1 + 1, p.2) + u (p.1 - 1, p.2) + u (p.1, p.2 + 1) + u (p.1, p.2 - 1) - 4 * u p :=
  rfl

/-- The discrete 2D Laplacian vanishes on spatially constant lattice fields. -/
theorem latticeLaplacian2D_const (a : ℝ) (p : ℤ × ℤ) :
    latticeLaplacian2D (fun _ ↦ a) p = 0 := by
  simp [latticeLaplacian2D_apply]
  ring

/-- Additivity of the 2D lattice Laplacian. -/
theorem latticeLaplacian2D_add (u v : ℤ × ℤ → ℝ) (p : ℤ × ℤ) :
    latticeLaplacian2D (fun q ↦ u q + v q) p =
      latticeLaplacian2D u p + latticeLaplacian2D v p := by
  simp [latticeLaplacian2D_apply]
  ring

/-- Scalar multiplication commutes with the 2D lattice Laplacian. -/
theorem latticeLaplacian2D_const_mul (a : ℝ) (u : ℤ × ℤ → ℝ) (p : ℤ × ℤ) :
    latticeLaplacian2D (fun q ↦ a * u q) p = a * latticeLaplacian2D u p := by
  simp [latticeLaplacian2D_apply]
  ring

/-! ### 2. Positive epidemiological parameter bundles -/

/-- Positive epidemiological and diffusion parameters of the decoupled `(S, I)` subsystem of the
two-dimensional lattice SIR model with saturated incidence. -/
@[ext]
structure SIRWaveParams where
  /-- Diffusion coefficient of susceptible individuals. -/
  d₁ : ℝ
  /-- Diffusion coefficient of infected individuals. -/
  d₂ : ℝ
  /-- Constant recruitment rate into the susceptible compartment. -/
  Λ : ℝ
  /-- Disease transmission rate coefficient. -/
  β : ℝ
  /-- Saturation nonlinearity coefficient in the incidence term. -/
  α : ℝ
  /-- Natural mortality rate of susceptible and removed individuals. -/
  μ₁ : ℝ
  /-- Mortality and removal rate of infected individuals. -/
  μ₂ : ℝ
  /-- Positivity of susceptible diffusion `d₁`. -/
  hd₁ : 0 < d₁
  /-- Positivity of infected diffusion `d₂`. -/
  hd₂ : 0 < d₂
  /-- Positivity of recruitment `Λ`. -/
  hΛ : 0 < Λ
  /-- Positivity of transmission rate `β`. -/
  hβ : 0 < β
  /-- Positivity of saturation factor `α`. -/
  hα : 0 < α
  /-- Positivity of natural mortality `μ₁`. -/
  hμ₁ : 0 < μ₁
  /-- Positivity of infected removal/mortality `μ₂`. -/
  hμ₂ : 0 < μ₂

/-- Full parameter bundle for the three-compartment `(S, I, R)` two-dimensional lattice system,
extending `SIRWaveParams` with removed diffusion `d₃ > 0` and recovery rate `γ > 0`. -/
@[ext]
structure SIRFullParams extends SIRWaveParams where
  /-- Diffusion coefficient of removed individuals. -/
  d₃ : ℝ
  /-- Recovery rate from the infected compartment into the removed compartment. -/
  γ : ℝ
  /-- Positivity of removed diffusion `d₃`. -/
  hd₃ : 0 < d₃
  /-- Positivity of recovery rate `γ`. -/
  hγ : 0 < γ

/-- Concrete non-degenerate parameter tuple in the supercritical regime (`s0 = 2`,
`basicReprodNum = 4 > 1`). -/
noncomputable def exampleSIRWaveParams : SIRWaveParams where
  d₁ := 1
  d₂ := 1
  Λ := 2
  β := 2
  α := 1 / 10
  μ₁ := 1
  μ₂ := 1
  hd₁ := by norm_num
  hd₂ := by norm_num
  hΛ := by norm_num
  hβ := by norm_num
  hα := by norm_num
  hμ₁ := by norm_num
  hμ₂ := by norm_num

@[simp, grind =] lemma exampleSIRWaveParams_d₁ : exampleSIRWaveParams.d₁ = 1 := rfl
@[simp, grind =] lemma exampleSIRWaveParams_d₂ : exampleSIRWaveParams.d₂ = 1 := rfl
@[simp, grind =] lemma exampleSIRWaveParams_Λ : exampleSIRWaveParams.Λ = 2 := rfl
@[simp, grind =] lemma exampleSIRWaveParams_β : exampleSIRWaveParams.β = 2 := rfl
@[simp, grind =] lemma exampleSIRWaveParams_α : exampleSIRWaveParams.α = 1 / 10 := rfl
@[simp, grind =] lemma exampleSIRWaveParams_μ₁ : exampleSIRWaveParams.μ₁ = 1 := rfl
@[simp, grind =] lemma exampleSIRWaveParams_μ₂ : exampleSIRWaveParams.μ₂ = 1 := rfl

/-- Concrete non-degenerate full `(S, I, R)` parameter tuple extending `exampleSIRWaveParams` with
`d₃ = 1` and `γ = 1`. -/
noncomputable def exampleSIRFullParams : SIRFullParams where
  toSIRWaveParams := exampleSIRWaveParams
  d₃ := 1
  γ := 1
  hd₃ := by norm_num
  hγ := by norm_num

@[simp, grind =]
lemma exampleSIRFullParams_toSIRWaveParams :
    exampleSIRFullParams.toSIRWaveParams = exampleSIRWaveParams :=
  rfl

@[simp, grind =] lemma exampleSIRFullParams_d₃ : exampleSIRFullParams.d₃ = 1 := rfl
@[simp, grind =] lemma exampleSIRFullParams_γ : exampleSIRFullParams.γ = 1 := rfl

/-- Default inhabitant of `SIRWaveParams` given by `exampleSIRWaveParams`. -/
noncomputable instance instInhabitedSIRWaveParams : Inhabited SIRWaveParams :=
  ⟨exampleSIRWaveParams⟩

/-- Default inhabitant of `SIRFullParams` given by `exampleSIRFullParams`. -/
noncomputable instance instInhabitedSIRFullParams : Inhabited SIRFullParams :=
  ⟨exampleSIRFullParams⟩

/-! ### 3. Saturated incidence rate and 2D lattice SIR ODE system -/

/-- Saturated disease incidence rate `β s i / (1 + α i)`. -/
noncomputable def sirIncidence (P : SIRWaveParams) (s i : ℝ) : ℝ :=
  P.β * s * i / (1 + P.α * i)

lemma sirIncidence_def (P : SIRWaveParams) :
    sirIncidence P = fun s i ↦ P.β * s * i / (1 + P.α * i) :=
  rfl

@[simp, grind =]
lemma sirIncidence_apply (P : SIRWaveParams) (s i : ℝ) :
    sirIncidence P s i = P.β * s * i / (1 + P.α * i) :=
  rfl

lemma sirIncidence_zero_left (P : SIRWaveParams) (i : ℝ) :
    sirIncidence P 0 i = 0 := by
  simp [sirIncidence_apply]

lemma sirIncidence_zero_right (P : SIRWaveParams) (s : ℝ) :
    sirIncidence P s 0 = 0 := by
  simp [sirIncidence_apply]

/-- For nonnegative infected density `i ≥ 0`, the saturation denominator `1 + α i` is strictly
positive. -/
theorem SIRWaveParams.one_add_α_mul_pos (P : SIRWaveParams) {i : ℝ} (hi : 0 ≤ i) :
    0 < 1 + P.α * i := by
  have hα := P.hα
  positivity

/-- Nonnegativity of `sirIncidence P s i` on the biological quadrant `s ≥ 0`, `i ≥ 0`. -/
theorem sirIncidence_nonneg (P : SIRWaveParams) {s i : ℝ} (hs : 0 ≤ s) (hi : 0 ≤ i) :
    0 ≤ sirIncidence P s i := by
  have hβ := P.hβ
  have hden := P.one_add_α_mul_pos hi
  rw [sirIncidence_apply]
  positivity

/-- Strict positivity of `sirIncidence P s i` when `s > 0` and `i > 0`. -/
theorem sirIncidence_pos (P : SIRWaveParams) {s i : ℝ} (hs : 0 < s) (hi : 0 < i) :
    0 < sirIncidence P s i := by
  have hβ := P.hβ
  have hden := P.one_add_α_mul_pos hi.le
  rw [sirIncidence_apply]
  positivity

/-- Exact algebraic difference of `sirIncidence P s` across two nonnegative infected levels. -/
theorem sirIncidence_sub_sirIncidence_right (P : SIRWaveParams) (s : ℝ) {i₁ i₂ : ℝ}
    (hi₁ : 0 ≤ i₁) (hi₂ : 0 ≤ i₂) :
    sirIncidence P s i₁ - sirIncidence P s i₂ =
      P.β * s * (i₁ - i₂) / ((1 + P.α * i₁) * (1 + P.α * i₂)) := by
  have h₁ : 1 + P.α * i₁ ≠ 0 := (P.one_add_α_mul_pos hi₁).ne'
  have h₂ : 1 + P.α * i₂ ≠ 0 := (P.one_add_α_mul_pos hi₂).ne'
  rw [sirIncidence_apply, sirIncidence_apply, div_sub_div _ _ h₁ h₂]
  congr 1
  ring

/-- Monotonicity of `sirIncidence P s i` in `s` for fixed `i ≥ 0`. -/
theorem sirIncidence_mono_left (P : SIRWaveParams) {s₁ s₂ i : ℝ} (hs : s₁ ≤ s₂) (hi : 0 ≤ i) :
    sirIncidence P s₁ i ≤ sirIncidence P s₂ i := by
  have hden := P.one_add_α_mul_pos hi
  have hnum : P.β * s₁ * i ≤ P.β * s₂ * i :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs P.hβ.le) hi
  simpa only [sirIncidence_apply] using div_le_div_of_nonneg_right hnum hden.le

/-- Monotonicity of `sirIncidence P s i` in `i ≥ 0` for fixed `s ≥ 0`. -/
theorem sirIncidence_mono_right (P : SIRWaveParams) {s i₁ i₂ : ℝ} (hs : 0 ≤ s)
    (hi₁ : 0 ≤ i₁) (hi : i₁ ≤ i₂) :
    sirIncidence P s i₁ ≤ sirIncidence P s i₂ := by
  have hi₂ : 0 ≤ i₂ := hi₁.trans hi
  have hdiff := sirIncidence_sub_sirIncidence_right P s hi₂ hi₁
  have hβ := P.hβ
  have hd₁ := P.one_add_α_mul_pos hi₂
  have hd₂ := P.one_add_α_mul_pos hi₁
  have hsub : 0 ≤ i₂ - i₁ := sub_nonneg.mpr hi
  have hnonneg : 0 ≤ sirIncidence P s i₂ - sirIncidence P s i₁ := by
    rw [hdiff]
    positivity
  linarith

/-- Bilinear upper bound `sirIncidence P s i ≤ β s i` for `s ≥ 0`, `i ≥ 0`. -/
theorem sirIncidence_le_mul (P : SIRWaveParams) {s i : ℝ} (hs : 0 ≤ s) (hi : 0 ≤ i) :
    sirIncidence P s i ≤ P.β * s * i := by
  rw [sirIncidence_apply]
  have hβ := P.hβ
  have hα := P.hα
  have hnum : 0 ≤ P.β * s * i := by positivity
  have hden : 1 ≤ 1 + P.α * i := by nlinarith
  exact div_le_self hnum hden

/-- Saturation ceiling `sirIncidence P s i ≤ β s / α` for `s ≥ 0`, `i ≥ 0`. -/
theorem sirIncidence_le_div_α (P : SIRWaveParams) {s i : ℝ} (hs : 0 ≤ s) (hi : 0 ≤ i) :
    sirIncidence P s i ≤ P.β * s / P.α := by
  rw [sirIncidence_apply, div_le_div_iff₀ (P.one_add_α_mul_pos hi) P.hα]
  have hβ := P.hβ
  nlinarith

/-- Global Lipschitz bound on `sirIncidence` across nonnegative infected states using the
saturation bound `β / α` in the susceptible variable. -/
theorem abs_sirIncidence_sub_le (P : SIRWaveParams) (s₁ s₂ : ℝ) {i₁ i₂ : ℝ}
    (hi₁ : 0 ≤ i₁) (hi₂ : 0 ≤ i₂) :
    |sirIncidence P s₁ i₁ - sirIncidence P s₂ i₂| ≤
      P.β / P.α * |s₁ - s₂| + P.β * |s₂| * |i₁ - i₂| := by
  have hsplit :
      sirIncidence P s₁ i₁ - sirIncidence P s₂ i₂ =
        (sirIncidence P s₁ i₁ - sirIncidence P s₂ i₁) +
          (sirIncidence P s₂ i₁ - sirIncidence P s₂ i₂) := by ring
  rw [hsplit]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · have hleft :
        sirIncidence P s₁ i₁ - sirIncidence P s₂ i₁ =
          sirIncidence P 1 i₁ * (s₁ - s₂) := by
      simp only [sirIncidence_apply]
      ring
    rw [hleft, abs_mul, abs_of_nonneg (sirIncidence_nonneg P zero_le_one hi₁)]
    have hceil' : sirIncidence P 1 i₁ ≤ P.β / P.α := by
      simpa only [mul_one] using sirIncidence_le_div_α P zero_le_one hi₁
    exact mul_le_mul_of_nonneg_right hceil' (abs_nonneg _)
  · rw [sirIncidence_sub_sirIncidence_right P s₂ hi₁ hi₂, abs_div, abs_mul, abs_mul,
      abs_of_pos P.hβ]
    have hd₁ := P.one_add_α_mul_pos hi₁
    have hd₂ := P.one_add_α_mul_pos hi₂
    have hαi₁ : 0 ≤ P.α * i₁ := mul_nonneg P.hα.le hi₁
    have hαi₂ : 0 ≤ P.α * i₂ := mul_nonneg P.hα.le hi₂
    have hden : 1 ≤ |(1 + P.α * i₁) * (1 + P.α * i₂)| := by
      rw [abs_of_pos (mul_pos hd₁ hd₂)]
      nlinarith
    have hnum_nonneg : 0 ≤ P.β * |s₂| * |i₁ - i₂| :=
      mul_nonneg (mul_nonneg P.hβ.le (abs_nonneg s₂)) (abs_nonneg (i₁ - i₂))
    exact div_le_self hnum_nonneg hden

/-- Pointwise Lipschitz bound on `sirIncidence` retaining the factor `β i₁` on `|s₁ - s₂|`. -/
theorem abs_sirIncidence_sub_le_mul (P : SIRWaveParams) (s₁ s₂ : ℝ) {i₁ i₂ : ℝ}
    (hi₁ : 0 ≤ i₁) (hi₂ : 0 ≤ i₂) :
    |sirIncidence P s₁ i₁ - sirIncidence P s₂ i₂| ≤
      P.β * i₁ * |s₁ - s₂| + P.β * |s₂| * |i₁ - i₂| := by
  have hsplit :
      sirIncidence P s₁ i₁ - sirIncidence P s₂ i₂ =
        (sirIncidence P s₁ i₁ - sirIncidence P s₂ i₁) +
          (sirIncidence P s₂ i₁ - sirIncidence P s₂ i₂) := by ring
  rw [hsplit]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · have hleft :
        sirIncidence P s₁ i₁ - sirIncidence P s₂ i₁ =
          sirIncidence P 1 i₁ * (s₁ - s₂) := by
      simp only [sirIncidence_apply]
      ring
    rw [hleft, abs_mul, abs_of_nonneg (sirIncidence_nonneg P zero_le_one hi₁)]
    have hceil := sirIncidence_le_mul P zero_le_one hi₁
    have hceil' : sirIncidence P 1 i₁ ≤ P.β * i₁ := by linarith
    exact mul_le_mul_of_nonneg_right hceil' (abs_nonneg _)
  · rw [sirIncidence_sub_sirIncidence_right P s₂ hi₁ hi₂, abs_div, abs_mul, abs_mul,
      abs_of_pos P.hβ]
    have hd₁ := P.one_add_α_mul_pos hi₁
    have hd₂ := P.one_add_α_mul_pos hi₂
    have hαi₁ : 0 ≤ P.α * i₁ := mul_nonneg P.hα.le hi₁
    have hαi₂ : 0 ≤ P.α * i₂ := mul_nonneg P.hα.le hi₂
    have hden : 1 ≤ |(1 + P.α * i₁) * (1 + P.α * i₂)| := by
      rw [abs_of_pos (mul_pos hd₁ hd₂)]
      nlinarith
    have hnum_nonneg : 0 ≤ P.β * |s₂| * |i₁ - i₂| :=
      mul_nonneg (mul_nonneg P.hβ.le (abs_nonneg s₂)) (abs_nonneg (i₁ - i₂))
    exact div_le_self hnum_nonneg hden

/-- Continuity of `x ↦ sirIncidence P (S x) (I x)` whenever `S` and `I` are continuous and the
denominator `1 + α I(x)` never vanishes. -/
theorem continuous_sirIncidence {X : Type*} [TopologicalSpace X] (P : SIRWaveParams)
    {S I : X → ℝ} (hS : Continuous S) (hI : Continuous I)
    (hden : ∀ x, 1 + P.α * I x ≠ 0) :
    Continuous (fun x ↦ sirIncidence P (S x) (I x)) := by
  rw [sirIncidence_def]
  exact (((continuous_const.mul hS).mul hI).div
    (continuous_const.add (continuous_const.mul hI)) hden)

/-- Predicate stating that `(S, I, R)` solves the full three-compartment two-dimensional lattice
SIR ODE system on `ℤ × ℤ × ℝ`. -/
def IsLatticeSIRSolution (P : SIRFullParams) (S I R : ℤ × ℤ → ℝ → ℝ) : Prop :=
  (∀ (p : ℤ × ℤ) (t : ℝ),
    HasDerivAt (S p)
      (P.d₁ * latticeLaplacian2D (fun q ↦ S q t) p + P.Λ -
        sirIncidence P.toSIRWaveParams (S p t) (I p t) - P.μ₁ * S p t) t) ∧
  (∀ (p : ℤ × ℤ) (t : ℝ),
    HasDerivAt (I p)
      (P.d₂ * latticeLaplacian2D (fun q ↦ I q t) p +
        sirIncidence P.toSIRWaveParams (S p t) (I p t) - P.μ₂ * I p t) t) ∧
  (∀ (p : ℤ × ℤ) (t : ℝ),
    HasDerivAt (R p)
      (P.d₃ * latticeLaplacian2D (fun q ↦ R q t) p + P.γ * I p t - P.μ₁ * R p t) t)

lemma isLatticeSIRSolution_def (P : SIRFullParams) (S I R : ℤ × ℤ → ℝ → ℝ) :
    IsLatticeSIRSolution P S I R =
      ((∀ (p : ℤ × ℤ) (t : ℝ),
        HasDerivAt (S p)
          (P.d₁ * latticeLaplacian2D (fun q ↦ S q t) p + P.Λ -
            sirIncidence P.toSIRWaveParams (S p t) (I p t) - P.μ₁ * S p t) t) ∧
      (∀ (p : ℤ × ℤ) (t : ℝ),
        HasDerivAt (I p)
          (P.d₂ * latticeLaplacian2D (fun q ↦ I q t) p +
            sirIncidence P.toSIRWaveParams (S p t) (I p t) - P.μ₂ * I p t) t) ∧
      (∀ (p : ℤ × ℤ) (t : ℝ),
        HasDerivAt (R p)
          (P.d₃ * latticeLaplacian2D (fun q ↦ R q t) p + P.γ * I p t - P.μ₁ * R p t) t)) :=
  rfl

@[simp, grind =]
lemma isLatticeSIRSolution_iff (P : SIRFullParams) (S I R : ℤ × ℤ → ℝ → ℝ) :
    IsLatticeSIRSolution P S I R ↔
      (∀ (p : ℤ × ℤ) (t : ℝ),
        HasDerivAt (S p)
          (P.d₁ * latticeLaplacian2D (fun q ↦ S q t) p + P.Λ -
            sirIncidence P.toSIRWaveParams (S p t) (I p t) - P.μ₁ * S p t) t) ∧
      (∀ (p : ℤ × ℤ) (t : ℝ),
        HasDerivAt (I p)
          (P.d₂ * latticeLaplacian2D (fun q ↦ I q t) p +
            sirIncidence P.toSIRWaveParams (S p t) (I p t) - P.μ₂ * I p t) t) ∧
      (∀ (p : ℤ × ℤ) (t : ℝ),
        HasDerivAt (R p)
          (P.d₃ * latticeLaplacian2D (fun q ↦ R q t) p + P.γ * I p t - P.μ₁ * R p t) t) :=
  Iff.rfl

/-- Predicate stating that `(S, I)` solves the decoupled two-compartment susceptible-infected
two-dimensional lattice ODE system on `ℤ × ℤ × ℝ`. -/
def IsLatticeSISolution (P : SIRWaveParams) (S I : ℤ × ℤ → ℝ → ℝ) : Prop :=
  (∀ (p : ℤ × ℤ) (t : ℝ),
    HasDerivAt (S p)
      (P.d₁ * latticeLaplacian2D (fun q ↦ S q t) p + P.Λ -
        sirIncidence P (S p t) (I p t) - P.μ₁ * S p t) t) ∧
  (∀ (p : ℤ × ℤ) (t : ℝ),
    HasDerivAt (I p)
      (P.d₂ * latticeLaplacian2D (fun q ↦ I q t) p +
        sirIncidence P (S p t) (I p t) - P.μ₂ * I p t) t)

lemma isLatticeSISolution_def (P : SIRWaveParams) (S I : ℤ × ℤ → ℝ → ℝ) :
    IsLatticeSISolution P S I =
      ((∀ (p : ℤ × ℤ) (t : ℝ),
        HasDerivAt (S p)
          (P.d₁ * latticeLaplacian2D (fun q ↦ S q t) p + P.Λ -
            sirIncidence P (S p t) (I p t) - P.μ₁ * S p t) t) ∧
      (∀ (p : ℤ × ℤ) (t : ℝ),
        HasDerivAt (I p)
          (P.d₂ * latticeLaplacian2D (fun q ↦ I q t) p +
            sirIncidence P (S p t) (I p t) - P.μ₂ * I p t) t)) :=
  rfl

@[simp, grind =]
lemma isLatticeSISolution_iff (P : SIRWaveParams) (S I : ℤ × ℤ → ℝ → ℝ) :
    IsLatticeSISolution P S I ↔
      (∀ (p : ℤ × ℤ) (t : ℝ),
        HasDerivAt (S p)
          (P.d₁ * latticeLaplacian2D (fun q ↦ S q t) p + P.Λ -
            sirIncidence P (S p t) (I p t) - P.μ₁ * S p t) t) ∧
      (∀ (p : ℤ × ℤ) (t : ℝ),
        HasDerivAt (I p)
          (P.d₂ * latticeLaplacian2D (fun q ↦ I q t) p +
            sirIncidence P (S p t) (I p t) - P.μ₂ * I p t) t) :=
  Iff.rfl

/-- Every solution of the full `(S, I, R)` lattice system restricts to a solution of the
decoupled `(S, I)` lattice subsystem. -/
theorem IsLatticeSIRSolution.isLatticeSISolution {P : SIRFullParams}
    {S I R : ℤ × ℤ → ℝ → ℝ} (h : IsLatticeSIRSolution P S I R) :
    IsLatticeSISolution P.toSIRWaveParams S I :=
  ⟨h.1, h.2.1⟩

/-! ### 4. Planar wave coordinate, directional shift operator, and wave profile system -/

/-- Planar traveling-wave coordinate `ξ = i cos θ + j sin θ + c t` at lattice site `p = (i, j)`
and time `t`, propagating in direction `θ` at speed `c`. -/
noncomputable def waveCoord (θ c : ℝ) (p : ℤ × ℤ) (t : ℝ) : ℝ :=
  (p.1 : ℝ) * Real.cos θ + (p.2 : ℝ) * Real.sin θ + c * t

lemma waveCoord_def (θ c : ℝ) :
    waveCoord θ c = fun p t ↦ (p.1 : ℝ) * Real.cos θ + (p.2 : ℝ) * Real.sin θ + c * t :=
  rfl

@[simp, grind =]
lemma waveCoord_apply (θ c : ℝ) (p : ℤ × ℤ) (t : ℝ) :
    waveCoord θ c p t = (p.1 : ℝ) * Real.cos θ + (p.2 : ℝ) * Real.sin θ + c * t :=
  rfl

lemma waveCoord_zero_site (θ c t : ℝ) :
    waveCoord θ c (0, 0) t = c * t := by
  simp [waveCoord_apply]

/-- Shifting the horizontal lattice index by `+1` advances `waveCoord` by `cos θ`. -/
theorem waveCoord_add_one_fst (θ c : ℝ) (p : ℤ × ℤ) (t : ℝ) :
    waveCoord θ c (p.1 + 1, p.2) t = waveCoord θ c p t + Real.cos θ := by
  simp only [waveCoord_apply, Int.cast_add, Int.cast_one]
  ring

/-- Shifting the horizontal lattice index by `-1` translates `waveCoord` by `-cos θ`. -/
theorem waveCoord_sub_one_fst (θ c : ℝ) (p : ℤ × ℤ) (t : ℝ) :
    waveCoord θ c (p.1 - 1, p.2) t = waveCoord θ c p t - Real.cos θ := by
  simp only [waveCoord_apply, Int.cast_sub, Int.cast_one]
  ring

/-- Shifting the vertical lattice index by `+1` advances `waveCoord` by `sin θ`. -/
theorem waveCoord_add_one_snd (θ c : ℝ) (p : ℤ × ℤ) (t : ℝ) :
    waveCoord θ c (p.1, p.2 + 1) t = waveCoord θ c p t + Real.sin θ := by
  simp only [waveCoord_apply, Int.cast_add, Int.cast_one]
  ring

/-- Shifting the vertical lattice index by `-1` translates `waveCoord` by `-sin θ`. -/
theorem waveCoord_sub_one_snd (θ c : ℝ) (p : ℤ × ℤ) (t : ℝ) :
    waveCoord θ c (p.1, p.2 - 1) t = waveCoord θ c p t - Real.sin θ := by
  simp only [waveCoord_apply, Int.cast_sub, Int.cast_one]
  ring

/-- Time derivative of `t ↦ waveCoord θ c p t` equals the wave speed `c`. -/
theorem hasDerivAt_waveCoord (θ c : ℝ) (p : ℤ × ℤ) (t : ℝ) :
    HasDerivAt (waveCoord θ c p) c t := by
  rw [waveCoord_def]
  have hlin : HasDerivAt (fun s : ℝ ↦ c * s) c t := by
    simpa using (hasDerivAt_id t).const_mul c
  convert (hasDerivAt_const t ((p.1 : ℝ) * Real.cos θ + (p.2 : ℝ) * Real.sin θ)).add hlin using 1
  ring

/-- The directional 4-shift operator
`𝔉[φ](ξ) = φ(ξ + sin θ) + φ(ξ - sin θ) + φ(ξ + cos θ) + φ(ξ - cos θ) - 4 φ(ξ)` induced on
one-dimensional wave profiles by the 2D lattice Laplacian. -/
noncomputable def waveShiftOp (θ : ℝ) (φ : ℝ → ℝ) (ξ : ℝ) : ℝ :=
  φ (ξ + Real.sin θ) + φ (ξ - Real.sin θ) + φ (ξ + Real.cos θ) + φ (ξ - Real.cos θ) - 4 * φ ξ

lemma waveShiftOp_def (θ : ℝ) (φ : ℝ → ℝ) :
    waveShiftOp θ φ = fun ξ ↦
      φ (ξ + Real.sin θ) + φ (ξ - Real.sin θ) + φ (ξ + Real.cos θ) + φ (ξ - Real.cos θ) -
        4 * φ ξ :=
  rfl

@[simp, grind =]
lemma waveShiftOp_apply (θ : ℝ) (φ : ℝ → ℝ) (ξ : ℝ) :
    waveShiftOp θ φ ξ =
      φ (ξ + Real.sin θ) + φ (ξ - Real.sin θ) + φ (ξ + Real.cos θ) + φ (ξ - Real.cos θ) -
        4 * φ ξ :=
  rfl

/-- `waveShiftOp` vanishes on constant profiles. -/
theorem waveShiftOp_const (θ a ξ : ℝ) :
    waveShiftOp θ (fun _ ↦ a) ξ = 0 := by
  simp [waveShiftOp_apply]
  ring

/-- Additivity of `waveShiftOp`. -/
theorem waveShiftOp_add (θ : ℝ) (φ ψ : ℝ → ℝ) (ξ : ℝ) :
    waveShiftOp θ (fun η ↦ φ η + ψ η) ξ = waveShiftOp θ φ ξ + waveShiftOp θ ψ ξ := by
  simp [waveShiftOp_apply]
  ring

/-- Subtraction compatibility of `waveShiftOp`. -/
theorem waveShiftOp_sub (θ : ℝ) (φ ψ : ℝ → ℝ) (ξ : ℝ) :
    waveShiftOp θ (fun η ↦ φ η - ψ η) ξ = waveShiftOp θ φ ξ - waveShiftOp θ ψ ξ := by
  simp [waveShiftOp_apply]
  ring

/-- Scalar linearity of `waveShiftOp`. -/
theorem waveShiftOp_const_mul (θ a : ℝ) (φ : ℝ → ℝ) (ξ : ℝ) :
    waveShiftOp θ (fun η ↦ a * φ η) ξ = a * waveShiftOp θ φ ξ := by
  simp [waveShiftOp_apply]
  ring

/-- Continuity of `waveShiftOp θ φ` whenever `φ` is continuous. -/
theorem continuous_waveShiftOp (θ : ℝ) {φ : ℝ → ℝ} (hφ : Continuous φ) :
    Continuous (waveShiftOp θ φ) := by
  rw [waveShiftOp_def]
  exact (((((hφ.comp (continuous_id.add continuous_const)).add
    (hφ.comp (continuous_id.sub continuous_const))).add
    (hφ.comp (continuous_id.add continuous_const))).add
    (hφ.comp (continuous_id.sub continuous_const))).sub (continuous_const.mul hφ))

/-- At any global minimum `ξ` of `φ`, `waveShiftOp θ φ ξ ≥ 0`. -/
theorem waveShiftOp_nonneg_of_forall_ge {θ : ℝ} {φ : ℝ → ℝ} {ξ : ℝ}
    (hmin : ∀ η : ℝ, φ ξ ≤ φ η) :
    0 ≤ waveShiftOp θ φ ξ := by
  rw [waveShiftOp_apply]
  have h₁ := hmin (ξ + Real.sin θ)
  have h₂ := hmin (ξ - Real.sin θ)
  have h₃ := hmin (ξ + Real.cos θ)
  have h₄ := hmin (ξ - Real.cos θ)
  linarith

/-- At any global maximum `ξ` of `φ`, `waveShiftOp θ φ ξ ≤ 0`. -/
theorem waveShiftOp_nonpos_of_forall_le {θ : ℝ} {φ : ℝ → ℝ} {ξ : ℝ}
    (hmax : ∀ η : ℝ, φ η ≤ φ ξ) :
    waveShiftOp θ φ ξ ≤ 0 := by
  rw [waveShiftOp_apply]
  have h₁ := hmax (ξ + Real.sin θ)
  have h₂ := hmax (ξ - Real.sin θ)
  have h₃ := hmax (ξ + Real.cos θ)
  have h₄ := hmax (ξ - Real.cos θ)
  linarith

/-- Monotonicity of `waveShiftOp θ φ ξ` under pointwise domination coinciding at `ξ`. -/
theorem waveShiftOp_le_of_pointwise_le (θ : ℝ) {φ ψ : ℝ → ℝ} {ξ : ℝ}
    (hle : ∀ η : ℝ, φ η ≤ ψ η) (heq : φ ξ = ψ ξ) :
    waveShiftOp θ φ ξ ≤ waveShiftOp θ ψ ξ := by
  simp only [waveShiftOp_apply]
  have h₁ := hle (ξ + Real.sin θ)
  have h₂ := hle (ξ - Real.sin θ)
  have h₃ := hle (ξ + Real.cos θ)
  have h₄ := hle (ξ - Real.cos θ)
  linarith

/-- Evaluating `latticeLaplacian2D` on a planar profile `q ↦ φ (waveCoord θ c q t)` yields
`waveShiftOp θ φ (waveCoord θ c p t)`. -/
theorem latticeLaplacian2D_waveCoord (θ c : ℝ) (φ : ℝ → ℝ) (p : ℤ × ℤ) (t : ℝ) :
    latticeLaplacian2D (fun q ↦ φ (waveCoord θ c q t)) p =
      waveShiftOp θ φ (waveCoord θ c p t) := by
  simp only [latticeLaplacian2D_apply, waveShiftOp_apply, waveCoord_add_one_fst,
    waveCoord_sub_one_fst, waveCoord_add_one_snd, waveCoord_sub_one_snd]
  ring

/-- Predicate stating that `(S, I)` is an everywhere differentiable solution of the traveling wave
functional differential system in direction `θ` with wave speed `c`. -/
def IsWaveProfileSolution (P : SIRWaveParams) (θ c : ℝ) (S I : ℝ → ℝ) : Prop :=
  Differentiable ℝ S ∧
    Differentiable ℝ I ∧
    (∀ ξ : ℝ,
      c * deriv S ξ =
        P.d₁ * waveShiftOp θ S ξ + P.Λ - sirIncidence P (S ξ) (I ξ) - P.μ₁ * S ξ) ∧
    (∀ ξ : ℝ,
      c * deriv I ξ =
        P.d₂ * waveShiftOp θ I ξ + sirIncidence P (S ξ) (I ξ) - P.μ₂ * I ξ)

lemma isWaveProfileSolution_def (P : SIRWaveParams) (θ c : ℝ) (S I : ℝ → ℝ) :
    IsWaveProfileSolution P θ c S I =
      (Differentiable ℝ S ∧
        Differentiable ℝ I ∧
        (∀ ξ : ℝ,
          c * deriv S ξ =
            P.d₁ * waveShiftOp θ S ξ + P.Λ - sirIncidence P (S ξ) (I ξ) - P.μ₁ * S ξ) ∧
        (∀ ξ : ℝ,
          c * deriv I ξ =
            P.d₂ * waveShiftOp θ I ξ + sirIncidence P (S ξ) (I ξ) - P.μ₂ * I ξ)) :=
  rfl

@[simp, grind =]
lemma isWaveProfileSolution_iff (P : SIRWaveParams) (θ c : ℝ) (S I : ℝ → ℝ) :
    IsWaveProfileSolution P θ c S I ↔
      Differentiable ℝ S ∧
        Differentiable ℝ I ∧
        (∀ ξ : ℝ,
          c * deriv S ξ =
            P.d₁ * waveShiftOp θ S ξ + P.Λ - sirIncidence P (S ξ) (I ξ) - P.μ₁ * S ξ) ∧
        (∀ ξ : ℝ,
          c * deriv I ξ =
            P.d₂ * waveShiftOp θ I ξ + sirIncidence P (S ξ) (I ξ) - P.μ₂ * I ξ) :=
  Iff.rfl

/-- Continuity of `S` for a wave profile solution `(S, I)`. -/
theorem IsWaveProfileSolution.continuous_S {P : SIRWaveParams} {θ c : ℝ} {S I : ℝ → ℝ}
    (h : IsWaveProfileSolution P θ c S I) : Continuous S :=
  h.1.continuous

/-- Continuity of `I` for a wave profile solution `(S, I)`. -/
theorem IsWaveProfileSolution.continuous_I {P : SIRWaveParams} {θ c : ℝ} {S I : ℝ → ℝ}
    (h : IsWaveProfileSolution P θ c S I) : Continuous I :=
  h.2.1.continuous

/-- Pointwise `HasDerivAt` formula for `S` when `c ≠ 0`. -/
theorem IsWaveProfileSolution.hasDerivAt_S {P : SIRWaveParams} {θ c : ℝ} {S I : ℝ → ℝ}
    (h : IsWaveProfileSolution P θ c S I) (hc : c ≠ 0) (ξ : ℝ) :
    HasDerivAt S
      ((P.d₁ * waveShiftOp θ S ξ + P.Λ - sirIncidence P (S ξ) (I ξ) - P.μ₁ * S ξ) / c) ξ := by
  have hderiv :
      deriv S ξ =
        (P.d₁ * waveShiftOp θ S ξ + P.Λ - sirIncidence P (S ξ) (I ξ) - P.μ₁ * S ξ) / c := by
    rw [eq_div_iff hc, mul_comm]
    exact h.2.2.1 ξ
  exact hderiv ▸ (h.1 ξ).hasDerivAt

/-- Pointwise `HasDerivAt` formula for `I` when `c ≠ 0`. -/
theorem IsWaveProfileSolution.hasDerivAt_I {P : SIRWaveParams} {θ c : ℝ} {S I : ℝ → ℝ}
    (h : IsWaveProfileSolution P θ c S I) (hc : c ≠ 0) (ξ : ℝ) :
    HasDerivAt I
      ((P.d₂ * waveShiftOp θ I ξ + sirIncidence P (S ξ) (I ξ) - P.μ₂ * I ξ) / c) ξ := by
  have hderiv :
      deriv I ξ =
        (P.d₂ * waveShiftOp θ I ξ + sirIncidence P (S ξ) (I ξ) - P.μ₂ * I ξ) / c := by
    rw [eq_div_iff hc, mul_comm]
    exact h.2.2.2 ξ
  exact hderiv ▸ (h.2.1 ξ).hasDerivAt

/-- Continuity of `deriv S` for a wave profile solution when `c ≠ 0` and `1 + α I(ξ) ≠ 0`. -/
theorem IsWaveProfileSolution.continuous_deriv_S {P : SIRWaveParams} {θ c : ℝ} {S I : ℝ → ℝ}
    (h : IsWaveProfileSolution P θ c S I) (hc : c ≠ 0) (hden : ∀ ξ, 1 + P.α * I ξ ≠ 0) :
    Continuous (deriv S) := by
  have hform :
      deriv S = fun ξ ↦
        (P.d₁ * waveShiftOp θ S ξ + P.Λ - sirIncidence P (S ξ) (I ξ) - P.μ₁ * S ξ) / c := by
    ext ξ
    exact (h.hasDerivAt_S hc ξ).deriv
  rw [hform]
  exact (((((continuous_const.mul (continuous_waveShiftOp θ h.continuous_S)).add
    continuous_const).sub (continuous_sirIncidence P h.continuous_S h.continuous_I hden)).sub
    (continuous_const.mul h.continuous_S)).div_const c)

/-- Continuity of `deriv I` for a wave profile solution when `c ≠ 0` and `1 + α I(ξ) ≠ 0`. -/
theorem IsWaveProfileSolution.continuous_deriv_I {P : SIRWaveParams} {θ c : ℝ} {S I : ℝ → ℝ}
    (h : IsWaveProfileSolution P θ c S I) (hc : c ≠ 0) (hden : ∀ ξ, 1 + P.α * I ξ ≠ 0) :
    Continuous (deriv I) := by
  have hform :
      deriv I = fun ξ ↦
        (P.d₂ * waveShiftOp θ I ξ + sirIncidence P (S ξ) (I ξ) - P.μ₂ * I ξ) / c := by
    ext ξ
    exact (h.hasDerivAt_I hc ξ).deriv
  rw [hform]
  exact ((((continuous_const.mul (continuous_waveShiftOp θ h.continuous_I)).add
    (continuous_sirIncidence P h.continuous_S h.continuous_I hden)).sub
    (continuous_const.mul h.continuous_I)).div_const c)

/-- Planar traveling-wave ansatz forward bridge: if `(S, I)` solves `IsWaveProfileSolution`, then
`S_p(t) = S(waveCoord θ c p t)` and `I_p(t) = I(waveCoord θ c p t)` solve `IsLatticeSISolution`. -/
theorem IsWaveProfileSolution.isLatticeSISolution {P : SIRWaveParams} {θ c : ℝ} {S I : ℝ → ℝ}
    (h : IsWaveProfileSolution P θ c S I) :
    IsLatticeSISolution P
      (fun p t ↦ S (waveCoord θ c p t))
      (fun p t ↦ I (waveCoord θ c p t)) := by
  refine ⟨fun p t ↦ ?_, fun p t ↦ ?_⟩
  · have hcomp : HasDerivAt (fun s ↦ S (waveCoord θ c p s))
        (deriv S (waveCoord θ c p t) * c) t :=
      ((h.1 (waveCoord θ c p t)).hasDerivAt).comp t (hasDerivAt_waveCoord θ c p t)
    have heq :
        deriv S (waveCoord θ c p t) * c =
          P.d₁ * latticeLaplacian2D (fun q ↦ S (waveCoord θ c q t)) p + P.Λ -
            sirIncidence P (S (waveCoord θ c p t)) (I (waveCoord θ c p t)) -
            P.μ₁ * S (waveCoord θ c p t) := by
      rw [mul_comm, h.2.2.1 (waveCoord θ c p t), latticeLaplacian2D_waveCoord]
    exact heq ▸ hcomp
  · have hcomp : HasDerivAt (fun s ↦ I (waveCoord θ c p s))
        (deriv I (waveCoord θ c p t) * c) t :=
      ((h.2.1 (waveCoord θ c p t)).hasDerivAt).comp t (hasDerivAt_waveCoord θ c p t)
    have heq :
        deriv I (waveCoord θ c p t) * c =
          P.d₂ * latticeLaplacian2D (fun q ↦ I (waveCoord θ c q t)) p +
            sirIncidence P (S (waveCoord θ c p t)) (I (waveCoord θ c p t)) -
            P.μ₂ * I (waveCoord θ c p t) := by
      rw [mul_comm, h.2.2.2 (waveCoord θ c p t), latticeLaplacian2D_waveCoord]
    exact heq ▸ hcomp

/-- Planar traveling-wave ansatz converse bridge: for any nonzero wave speed `c ≠ 0`, if the
ansatz `(p, t) ↦ (S(waveCoord θ c p t), I(waveCoord θ c p t))` solves `IsLatticeSISolution`, then
`(S, I)` solves `IsWaveProfileSolution P θ c S I`. -/
theorem IsLatticeSISolution.isWaveProfileSolution_of_waveCoord {P : SIRWaveParams} {θ c : ℝ}
    {S I : ℝ → ℝ} (hc : c ≠ 0)
    (h : IsLatticeSISolution P
      (fun p t ↦ S (waveCoord θ c p t))
      (fun p t ↦ I (waveCoord θ c p t))) :
    IsWaveProfileSolution P θ c S I := by
  have hS_deriv : ∀ ξ : ℝ,
      HasDerivAt S
        ((P.d₁ * waveShiftOp θ S ξ + P.Λ - sirIncidence P (S ξ) (I ξ) - P.μ₁ * S ξ) / c) ξ := by
    intro ξ
    have ht : HasDerivAt (fun t ↦ S (c * t))
        (P.d₁ * waveShiftOp θ S ξ + P.Λ - sirIncidence P (S ξ) (I ξ) - P.μ₁ * S ξ) (ξ / c) := by
      have ht₀ : HasDerivAt (fun t ↦ S (waveCoord θ c (0, 0) t)) _ (ξ / c) := h.1 (0, 0) (ξ / c)
      rw [latticeLaplacian2D_waveCoord] at ht₀
      simpa only [waveCoord_zero_site, mul_div_cancel₀ ξ hc] using ht₀
    have hlin : HasDerivAt (fun η : ℝ ↦ η / c) (1 / c) ξ := by
      simpa using (hasDerivAt_id ξ).div_const c
    have hcomp := HasDerivAt.comp (h₂ := fun t ↦ S (c * t)) ξ ht hlin
    convert hcomp using 1
    · ext η
      simp [mul_div_cancel₀ η hc]
    · ring
  have hI_deriv : ∀ ξ : ℝ,
      HasDerivAt I
        ((P.d₂ * waveShiftOp θ I ξ + sirIncidence P (S ξ) (I ξ) - P.μ₂ * I ξ) / c) ξ := by
    intro ξ
    have ht : HasDerivAt (fun t ↦ I (c * t))
        (P.d₂ * waveShiftOp θ I ξ + sirIncidence P (S ξ) (I ξ) - P.μ₂ * I ξ) (ξ / c) := by
      have ht₀ : HasDerivAt (fun t ↦ I (waveCoord θ c (0, 0) t)) _ (ξ / c) := h.2 (0, 0) (ξ / c)
      rw [latticeLaplacian2D_waveCoord] at ht₀
      simpa only [waveCoord_zero_site, mul_div_cancel₀ ξ hc] using ht₀
    have hlin : HasDerivAt (fun η : ℝ ↦ η / c) (1 / c) ξ := by
      simpa using (hasDerivAt_id ξ).div_const c
    have hcomp := HasDerivAt.comp (h₂ := fun t ↦ I (c * t)) ξ ht hlin
    convert hcomp using 1
    · ext η
      simp [mul_div_cancel₀ η hc]
    · ring
  refine ⟨fun ξ ↦ (hS_deriv ξ).differentiableAt, fun ξ ↦ (hI_deriv ξ).differentiableAt,
    fun ξ ↦ ?_, fun ξ ↦ ?_⟩
  · rw [(hS_deriv ξ).deriv, mul_div_cancel₀ _ hc]
  · rw [(hI_deriv ξ).deriv, mul_div_cancel₀ _ hc]

/-- Exact equivalence between the 2D lattice `(S, I)` ODE system under the planar wave ansatz and
the 1D wave profile functional differential system whenever `c ≠ 0`. -/
theorem isLatticeSISolution_waveCoord_iff (P : SIRWaveParams) (θ : ℝ) {c : ℝ} (hc : c ≠ 0)
    (S I : ℝ → ℝ) :
    IsLatticeSISolution P
      (fun p t ↦ S (waveCoord θ c p t))
      (fun p t ↦ I (waveCoord θ c p t)) ↔
      IsWaveProfileSolution P θ c S I :=
  ⟨fun h ↦ h.isWaveProfileSolution_of_waveCoord hc, fun h ↦ h.isLatticeSISolution⟩

/-! ### 5. Equilibria, basic reproduction number, and traveling wave predicate -/

/-- Disease-free equilibrium susceptible density `S₀ = Λ / μ₁`. -/
noncomputable def SIRWaveParams.s0 (P : SIRWaveParams) : ℝ :=
  P.Λ / P.μ₁

lemma SIRWaveParams.s0_def (P : SIRWaveParams) :
    P.s0 = P.Λ / P.μ₁ :=
  rfl

/-- Positivity of the disease-free susceptible density `S₀`. -/
theorem SIRWaveParams.s0_pos (P : SIRWaveParams) : 0 < P.s0 :=
  div_pos P.hΛ P.hμ₁

/-- Equilibrium balance `μ₁ * S₀ = Λ` at the disease-free steady state. -/
theorem SIRWaveParams.μ₁_mul_s0 (P : SIRWaveParams) : P.μ₁ * P.s0 = P.Λ :=
  mul_div_cancel₀ P.Λ P.hμ₁.ne'

@[simp, grind =]
lemma exampleSIRWaveParams_s0 : exampleSIRWaveParams.s0 = 2 := by
  norm_num [SIRWaveParams.s0_def]

/-- Exact deficit identity comparing linearized disease-free incidence `β S₀ i` with saturated
incidence `sirIncidence P s i`. -/
theorem sub_sirIncidence_eq (P : SIRWaveParams) (s i : ℝ) (hi : 0 ≤ i) :
    P.β * P.s0 * i - sirIncidence P s i =
      (P.β * (P.s0 - s) * i + P.α * P.β * P.s0 * i ^ 2) / (1 + P.α * i) := by
  have hden : 1 + P.α * i ≠ 0 := (P.one_add_α_mul_pos hi).ne'
  rw [sirIncidence_apply, eq_comm, div_eq_iff hden, sub_mul, div_mul_cancel₀ _ hden]
  ring

/-- Basic reproduction number `ℜ₀ = β S₀ / μ₂` of the 2D lattice SIR model. -/
noncomputable def SIRWaveParams.basicReprodNum (P : SIRWaveParams) : ℝ :=
  P.β * P.s0 / P.μ₂

lemma SIRWaveParams.basicReprodNum_def (P : SIRWaveParams) :
    P.basicReprodNum = P.β * P.s0 / P.μ₂ :=
  rfl

/-- Positivity of the basic reproduction number `ℜ₀`. -/
theorem SIRWaveParams.basicReprodNum_pos (P : SIRWaveParams) : 0 < P.basicReprodNum := by
  rw [SIRWaveParams.basicReprodNum_def]
  exact div_pos (mul_pos P.hβ P.s0_pos) P.hμ₂

/-- Characterization `1 < ℜ₀ ↔ μ₂ < β S₀`. -/
theorem SIRWaveParams.basicReprodNum_gt_one_iff (P : SIRWaveParams) :
    1 < P.basicReprodNum ↔ P.μ₂ < P.β * P.s0 := by
  rw [SIRWaveParams.basicReprodNum_def, one_lt_div P.hμ₂]

/-- Net initial invasion growth rate `β S₀ - μ₂` is strictly positive when `1 < ℜ₀`. -/
theorem SIRWaveParams.β_mul_s0_sub_μ₂_pos {P : SIRWaveParams} (hR : 1 < P.basicReprodNum) :
    0 < P.β * P.s0 - P.μ₂ :=
  sub_pos.mpr (P.basicReprodNum_gt_one_iff.mp hR)

@[simp, grind =]
lemma exampleSIRWaveParams_basicReprodNum : exampleSIRWaveParams.basicReprodNum = 4 := by
  norm_num [SIRWaveParams.basicReprodNum_def, exampleSIRWaveParams_s0]

/-- Concrete verification that `exampleSIRWaveParams` lies in the supercritical regime `1 < ℜ₀`. -/
theorem exampleSIRWaveParams_basicReprodNum_gt_one : 1 < exampleSIRWaveParams.basicReprodNum := by
  simp

/-- Infected component `I* = μ₁ (β S₀ - μ₂) / (μ₂ (β + α μ₁))` of the endemic equilibrium. -/
noncomputable def SIRWaveParams.iStar (P : SIRWaveParams) : ℝ :=
  P.μ₁ * (P.β * P.s0 - P.μ₂) / (P.μ₂ * (P.β + P.α * P.μ₁))

lemma SIRWaveParams.iStar_def (P : SIRWaveParams) :
    P.iStar = P.μ₁ * (P.β * P.s0 - P.μ₂) / (P.μ₂ * (P.β + P.α * P.μ₁)) :=
  rfl

/-- Susceptible component `S* = μ₂ (1 + α I*) / β` of the endemic equilibrium. -/
noncomputable def SIRWaveParams.sStar (P : SIRWaveParams) : ℝ :=
  P.μ₂ * (1 + P.α * P.iStar) / P.β

lemma SIRWaveParams.sStar_def (P : SIRWaveParams) :
    P.sStar = P.μ₂ * (1 + P.α * P.iStar) / P.β :=
  rfl

/-- When `1 < ℜ₀`, the endemic infected density `I*` is strictly positive. -/
theorem SIRWaveParams.iStar_pos {P : SIRWaveParams} (hR : 1 < P.basicReprodNum) :
    0 < P.iStar := by
  rw [SIRWaveParams.iStar_def]
  have hnum : 0 < P.μ₁ * (P.β * P.s0 - P.μ₂) := mul_pos P.hμ₁ (P.β_mul_s0_sub_μ₂_pos hR)
  have hden : 0 < P.μ₂ * (P.β + P.α * P.μ₁) :=
    mul_pos P.hμ₂ (add_pos P.hβ (mul_pos P.hα P.hμ₁))
  exact div_pos hnum hden

/-- When `1 < ℜ₀`, the endemic susceptible density `S*` is strictly positive. -/
theorem SIRWaveParams.sStar_pos {P : SIRWaveParams} (hR : 1 < P.basicReprodNum) :
    0 < P.sStar := by
  rw [SIRWaveParams.sStar_def]
  exact div_pos (mul_pos P.hμ₂ (P.one_add_α_mul_pos (P.iStar_pos hR).le)) P.hβ

/-- Endemic infected equilibrium equation `sirIncidence P S* I* = μ₂ I*` when `1 < ℜ₀`. -/
theorem SIRWaveParams.sirIncidence_sStar_iStar {P : SIRWaveParams}
    (hR : 1 < P.basicReprodNum) :
    sirIncidence P P.sStar P.iStar = P.μ₂ * P.iStar := by
  have hden : 1 + P.α * P.iStar ≠ 0 := (P.one_add_α_mul_pos (P.iStar_pos hR).le).ne'
  rw [sirIncidence_apply, SIRWaveParams.sStar_def, div_eq_iff hden,
    mul_div_cancel₀ _ P.hβ.ne']
  ring

/-- Endemic susceptible equilibrium equation `Λ = sirIncidence P S* I* + μ₁ S*` when `1 < ℜ₀`. -/
theorem SIRWaveParams.Λ_eq_sirIncidence_add_μ₁_mul_sStar {P : SIRWaveParams}
    (hR : 1 < P.basicReprodNum) :
    P.Λ = sirIncidence P P.sStar P.iStar + P.μ₁ * P.sStar := by
  rw [P.sirIncidence_sStar_iStar hR]
  have hsum : P.μ₂ * (P.β + P.α * P.μ₁) ≠ 0 :=
    (mul_pos P.hμ₂ (add_pos P.hβ (mul_pos P.hα P.hμ₁))).ne'
  have hi_rel : P.iStar * (P.μ₂ * (P.β + P.α * P.μ₁)) = P.μ₁ * (P.β * P.s0 - P.μ₂) := by
    rw [SIRWaveParams.iStar_def, div_mul_cancel₀ _ hsum]
  have hs_rel : P.sStar * P.β = P.μ₂ * (1 + P.α * P.iStar) := by
    rw [SIRWaveParams.sStar_def, div_mul_cancel₀ _ P.hβ.ne']
  have hs0 : P.μ₁ * P.s0 = P.Λ := P.μ₁_mul_s0
  apply mul_left_cancel₀ P.hβ.ne'
  linear_combination P.β * hs0.symm - hi_rel - P.μ₁ * hs_rel

/-- When `1 < ℜ₀`, the endemic susceptible density satisfies `S* < S₀`. -/
theorem SIRWaveParams.sStar_lt_s0 {P : SIRWaveParams} (hR : 1 < P.basicReprodNum) :
    P.sStar < P.s0 := by
  have hbal := P.Λ_eq_sirIncidence_add_μ₁_mul_sStar hR
  rw [P.sirIncidence_sStar_iStar hR, ← P.μ₁_mul_s0] at hbal
  have hpos : 0 < P.μ₂ * P.iStar := mul_pos P.hμ₂ (P.iStar_pos hR)
  have hmul : P.μ₁ * P.sStar < P.μ₁ * P.s0 := by linarith
  exact lt_of_mul_lt_mul_left hmul P.hμ₁.le

/-- Existence and uniqueness of the positive endemic equilibrium: for any `s > 0` and `i > 0`,
`(s, i)` is a steady state of the `(S, I)` reaction kinetics if and only if `1 < ℜ₀`, `s = S*`,
and `i = I*`. -/
theorem SIRWaveParams.endemic_equilibrium_iff (P : SIRWaveParams) {s i : ℝ}
    (hs : 0 < s) (hi : 0 < i) :
    (P.Λ - sirIncidence P s i - P.μ₁ * s = 0 ∧ sirIncidence P s i - P.μ₂ * i = 0) ↔
      (1 < P.basicReprodNum ∧ s = P.sStar ∧ i = P.iStar) := by
  constructor
  · rintro ⟨h₁, h₂⟩
    have hinc : sirIncidence P s i = P.μ₂ * i := sub_eq_zero.mp h₂
    have hden_pos : 0 < 1 + P.α * i := P.one_add_α_mul_pos hi.le
    have hcancel : P.β * s = P.μ₂ * (1 + P.α * i) := by
      have hinc' := hinc
      rw [sirIncidence_apply, div_eq_iff hden_pos.ne'] at hinc'
      exact mul_right_cancel₀ hi.ne' (by linear_combination hinc')
    have hs_eq : s = P.μ₂ * (1 + P.α * i) / P.β := by
      rw [eq_div_iff P.hβ.ne']
      linear_combination hcancel
    have hΛ_bal : P.Λ = P.μ₂ * i + P.μ₁ * s := by linarith
    have hs0 : P.μ₁ * P.s0 = P.Λ := P.μ₁_mul_s0
    have hi_rel : i * (P.μ₂ * (P.β + P.α * P.μ₁)) = P.μ₁ * (P.β * P.s0 - P.μ₂) := by
      linear_combination P.β * hs0.symm - P.β * hΛ_bal - P.μ₁ * hcancel
    have hden_iStar : 0 < P.μ₂ * (P.β + P.α * P.μ₁) :=
      mul_pos P.hμ₂ (add_pos P.hβ (mul_pos P.hα P.hμ₁))
    have hnum_pos : 0 < P.μ₁ * (P.β * P.s0 - P.μ₂) := by
      rw [← hi_rel]
      exact mul_pos hi hden_iStar
    have hR : 1 < P.basicReprodNum := by
      rw [P.basicReprodNum_gt_one_iff]
      have hsub : 0 < P.β * P.s0 - P.μ₂ :=
        pos_of_mul_pos_right hnum_pos P.hμ₁.le
      linarith
    have hi_eq : i = P.iStar := by
      rw [SIRWaveParams.iStar_def, eq_div_iff hden_iStar.ne']
      exact hi_rel
    refine ⟨hR, ?_, hi_eq⟩
    rw [hs_eq, hi_eq, SIRWaveParams.sStar_def]
  · rintro ⟨hR, rfl, rfl⟩
    refine ⟨?_, ?_⟩
    · linarith [P.Λ_eq_sirIncidence_add_μ₁_mul_sStar hR]
    · linarith [P.sirIncidence_sStar_iStar hR]

/-- Predicate stating that `(S, I)` is a nonnegative traveling wave solution connecting the
disease-free equilibrium `(S₀, 0)` at `-∞` to the endemic equilibrium `(S*, I*)` at `+∞`. -/
def IsTravelingWave (P : SIRWaveParams) (θ c : ℝ) (S I : ℝ → ℝ) : Prop :=
  IsWaveProfileSolution P θ c S I ∧
    (∀ ξ : ℝ, 0 ≤ S ξ) ∧
    (∀ ξ : ℝ, 0 ≤ I ξ) ∧
    Tendsto (fun ξ ↦ (S ξ, I ξ)) atBot (𝓝 (P.s0, 0)) ∧
    Tendsto (fun ξ ↦ (S ξ, I ξ)) atTop (𝓝 (P.sStar, P.iStar))

lemma isTravelingWave_def (P : SIRWaveParams) (θ c : ℝ) (S I : ℝ → ℝ) :
    IsTravelingWave P θ c S I =
      (IsWaveProfileSolution P θ c S I ∧
        (∀ ξ : ℝ, 0 ≤ S ξ) ∧
        (∀ ξ : ℝ, 0 ≤ I ξ) ∧
        Tendsto (fun ξ ↦ (S ξ, I ξ)) atBot (𝓝 (P.s0, 0)) ∧
        Tendsto (fun ξ ↦ (S ξ, I ξ)) atTop (𝓝 (P.sStar, P.iStar))) :=
  rfl

@[simp, grind =]
lemma isTravelingWave_iff (P : SIRWaveParams) (θ c : ℝ) (S I : ℝ → ℝ) :
    IsTravelingWave P θ c S I ↔
      IsWaveProfileSolution P θ c S I ∧
        (∀ ξ : ℝ, 0 ≤ S ξ) ∧
        (∀ ξ : ℝ, 0 ≤ I ξ) ∧
        Tendsto (fun ξ ↦ (S ξ, I ξ)) atBot (𝓝 (P.s0, 0)) ∧
        Tendsto (fun ξ ↦ (S ξ, I ξ)) atTop (𝓝 (P.sStar, P.iStar)) :=
  Iff.rfl

/-- Componentwise asymptotic limit `S(ξ) → S₀` as `ξ → -∞`. -/
theorem IsTravelingWave.tendsto_S_atBot {P : SIRWaveParams} {θ c : ℝ} {S I : ℝ → ℝ}
    (h : IsTravelingWave P θ c S I) : Tendsto S atBot (𝓝 P.s0) :=
  (continuous_fst.tendsto (P.s0, (0 : ℝ))).comp h.2.2.2.1

/-- Componentwise asymptotic limit `I(ξ) → 0` as `ξ → -∞`. -/
theorem IsTravelingWave.tendsto_I_atBot {P : SIRWaveParams} {θ c : ℝ} {S I : ℝ → ℝ}
    (h : IsTravelingWave P θ c S I) : Tendsto I atBot (𝓝 0) :=
  (continuous_snd.tendsto (P.s0, (0 : ℝ))).comp h.2.2.2.1

/-- Componentwise asymptotic limit `S(ξ) → S*` as `ξ → +∞`. -/
theorem IsTravelingWave.tendsto_S_atTop {P : SIRWaveParams} {θ c : ℝ} {S I : ℝ → ℝ}
    (h : IsTravelingWave P θ c S I) : Tendsto S atTop (𝓝 P.sStar) :=
  (continuous_fst.tendsto (P.sStar, P.iStar)).comp h.2.2.2.2

/-- Componentwise asymptotic limit `I(ξ) → I*` as `ξ → +∞`. -/
theorem IsTravelingWave.tendsto_I_atTop {P : SIRWaveParams} {θ c : ℝ} {S I : ℝ → ℝ}
    (h : IsTravelingWave P θ c S I) : Tendsto I atTop (𝓝 P.iStar) :=
  (continuous_snd.tendsto (P.sStar, P.iStar)).comp h.2.2.2.2

/-- Constructor for `IsTravelingWave` from componentwise `atBot` and `atTop` limits. -/
theorem IsTravelingWave.of_tendsto {P : SIRWaveParams} {θ c : ℝ} {S I : ℝ → ℝ}
    (hsol : IsWaveProfileSolution P θ c S I)
    (hS_nonneg : ∀ ξ : ℝ, 0 ≤ S ξ) (hI_nonneg : ∀ ξ : ℝ, 0 ≤ I ξ)
    (hS_bot : Tendsto S atBot (𝓝 P.s0)) (hI_bot : Tendsto I atBot (𝓝 0))
    (hS_top : Tendsto S atTop (𝓝 P.sStar)) (hI_top : Tendsto I atTop (𝓝 P.iStar)) :
    IsTravelingWave P θ c S I :=
  ⟨hsol, hS_nonneg, hI_nonneg, hS_bot.prodMk_nhds hI_bot, hS_top.prodMk_nhds hI_top⟩

/-- Every traveling wave in the supercritical regime `1 < ℜ₀` has strictly positive infected
density somewhere and non-constant components `S` and `I`. -/
theorem IsTravelingWave.nontrivial {P : SIRWaveParams} {θ c : ℝ} {S I : ℝ → ℝ}
    (h : IsTravelingWave P θ c S I) (hR : 1 < P.basicReprodNum) :
    (∃ ξ : ℝ, 0 < I ξ) ∧ (¬ ∃ a : ℝ, ∀ ξ : ℝ, S ξ = a) ∧ (¬ ∃ a : ℝ, ∀ ξ : ℝ, I ξ = a) := by
  refine ⟨?_, ?_, ?_⟩
  · have h_ev : ∀ᶠ ξ in atTop, 0 < I ξ :=
      h.tendsto_I_atTop.eventually (lt_mem_nhds (P.iStar_pos hR))
    exact h_ev.exists
  · rintro ⟨a, ha⟩
    have hfun : S = fun _ ↦ a := funext ha
    have h₁ : Tendsto S atBot (𝓝 a) := by simp [hfun]
    have h₂ : Tendsto S atTop (𝓝 a) := by simp [hfun]
    have hs0 : P.s0 = a := tendsto_nhds_unique h.tendsto_S_atBot h₁
    have hsStar : P.sStar = a := tendsto_nhds_unique h.tendsto_S_atTop h₂
    exact (P.sStar_lt_s0 hR).ne (hsStar.trans hs0.symm)
  · rintro ⟨a, ha⟩
    have hfun : I = fun _ ↦ a := funext ha
    have h₁ : Tendsto I atBot (𝓝 a) := by simp [hfun]
    have h₂ : Tendsto I atTop (𝓝 a) := by simp [hfun]
    have hi0 : (0 : ℝ) = a := tendsto_nhds_unique h.tendsto_I_atBot h₁
    have hiStar : P.iStar = a := tendsto_nhds_unique h.tendsto_I_atTop h₂
    exact (P.iStar_pos hR).ne' (hiStar.trans hi0.symm)

/-! ### 6. Dispersion kernel, linearized wave equation, and characteristic function -/

/-- Two-dimensional lattice exponential dispersion kernel
`e^{λ sin θ} + e^{-λ sin θ} + e^{λ cos θ} + e^{-λ cos θ} - 4`. -/
noncomputable def dispersionKernel (θ lam : ℝ) : ℝ :=
  Real.exp (lam * Real.sin θ) + Real.exp (-lam * Real.sin θ) +
    Real.exp (lam * Real.cos θ) + Real.exp (-lam * Real.cos θ) - 4

lemma dispersionKernel_def (θ : ℝ) :
    dispersionKernel θ = fun lam ↦
      Real.exp (lam * Real.sin θ) + Real.exp (-lam * Real.sin θ) +
        Real.exp (lam * Real.cos θ) + Real.exp (-lam * Real.cos θ) - 4 :=
  rfl

@[simp, grind =]
lemma dispersionKernel_apply (θ lam : ℝ) :
    dispersionKernel θ lam =
      Real.exp (lam * Real.sin θ) + Real.exp (-lam * Real.sin θ) +
        Real.exp (lam * Real.cos θ) + Real.exp (-lam * Real.cos θ) - 4 :=
  rfl

lemma dispersionKernel_zero (θ : ℝ) : dispersionKernel θ 0 = 0 := by
  simp [dispersionKernel_apply]
  ring

lemma dispersionKernel_neg (θ lam : ℝ) :
    dispersionKernel θ (-lam) = dispersionKernel θ lam := by
  simp only [dispersionKernel_apply, neg_mul, neg_neg]
  ring

/-- Continuity of `dispersionKernel θ`. -/
theorem continuous_dispersionKernel (θ : ℝ) : Continuous (dispersionKernel θ) := by
  rw [dispersionKernel_def]
  exact (((((Real.continuous_exp.comp (continuous_id.mul continuous_const)).add
    (Real.continuous_exp.comp ((continuous_id.neg).mul continuous_const))).add
    (Real.continuous_exp.comp (continuous_id.mul continuous_const))).add
    (Real.continuous_exp.comp ((continuous_id.neg).mul continuous_const))).sub continuous_const)

/-- Elementary hyperbolic-cosine lower bound `2 ≤ e^u + e^{-u}` for all `u : ℝ`. -/
theorem two_le_exp_add_exp_neg (u : ℝ) : 2 ≤ Real.exp u + Real.exp (-u) := by
  have hsq : 0 ≤ (Real.exp u - 1) ^ 2 := sq_nonneg (Real.exp u - 1)
  have hid : Real.exp u * (Real.exp u + Real.exp (-u) - 2) = (Real.exp u - 1) ^ 2 := by
    have hprod : Real.exp u * Real.exp (-u) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    nlinarith
  have hnonneg : 0 ≤ Real.exp u + Real.exp (-u) - 2 :=
    nonneg_of_mul_nonneg_right (hid.symm ▸ hsq) (Real.exp_pos u)
  linarith

private lemma sq_le_exp_add_exp_neg_sub_two_nonneg {u : ℝ} (hu : 0 ≤ u) :
    u ^ 2 ≤ Real.exp u + Real.exp (-u) - 2 := by
  let g : ℝ → ℝ := fun x ↦ Real.exp x + Real.exp (-x) - 2 - x ^ 2
  let dg : ℝ → ℝ := fun x ↦ Real.exp x - Real.exp (-x) - 2 * x
  have hdg_deriv : ∀ x : ℝ, HasDerivAt dg (Real.exp x + Real.exp (-x) - 2) x := by
    intro x
    have h₁ := Real.hasDerivAt_exp x
    have h₂ : HasDerivAt (fun y : ℝ ↦ Real.exp (-y)) (-Real.exp (-x)) x := by
      convert (hasDerivAt_neg x).exp using 1
      ring
    have h₃ : HasDerivAt (fun y : ℝ ↦ 2 * y) 2 x := by
      simpa using (hasDerivAt_id x).const_mul 2
    convert (h₁.sub h₂).sub h₃ using 1
    ring
  have hg_deriv : ∀ x : ℝ, HasDerivAt g (dg x) x := by
    intro x
    have h₁ := Real.hasDerivAt_exp x
    have h₂ : HasDerivAt (fun y : ℝ ↦ Real.exp (-y)) (-Real.exp (-x)) x := by
      convert (hasDerivAt_neg x).exp using 1
      ring
    have h₃ : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * x) x := by
      simpa using hasDerivAt_pow 2 x
    convert ((h₁.add h₂).sub (hasDerivAt_const x (2 : ℝ))).sub h₃ using 1
    ring
  have hdg_mono : Monotone dg :=
    monotone_of_deriv_nonneg (fun x ↦ (hdg_deriv x).differentiableAt) fun x ↦ by
      rw [(hdg_deriv x).deriv]
      linarith [two_le_exp_add_exp_neg x]
  have hdg0 : dg 0 = 0 := by simp [dg]
  have hg0 : g 0 = 0 := by
    simp [g]
    ring
  rcases eq_or_lt_of_le hu with rfl | hpos
  · norm_num
  · have hg_cont : Continuous g :=
      continuous_iff_continuousAt.mpr fun x ↦ (hg_deriv x).continuousAt
    obtain ⟨ξ, hξ, hslope⟩ :=
      exists_hasDerivAt_eq_slope g dg hpos hg_cont.continuousOn (fun x _ ↦ hg_deriv x)
    have hdξ : 0 ≤ dg ξ := hdg0 ▸ hdg_mono hξ.1.le
    rw [eq_div_iff (sub_pos.mpr hpos).ne'] at hslope
    have hprod : 0 ≤ dg ξ * (u - 0) := mul_nonneg hdξ (sub_pos.mpr hpos).le
    have hgu : 0 ≤ g u := by linarith
    dsimp only [g] at hgu
    linarith

private lemma sq_le_exp_add_exp_neg_sub_two (u : ℝ) :
    u ^ 2 ≤ Real.exp u + Real.exp (-u) - 2 := by
  rcases le_total 0 u with hu | hu
  · exact sq_le_exp_add_exp_neg_sub_two_nonneg hu
  · have h := sq_le_exp_add_exp_neg_sub_two_nonneg (neg_nonneg.mpr hu)
    simpa only [neg_sq, neg_neg, add_comm (Real.exp (-u)) (Real.exp u)] using h

/-- Direction-uniform quadratic lower bound `lam ^ 2 ≤ dispersionKernel θ lam` for all
`θ, lam : ℝ`. -/
theorem sq_le_dispersionKernel (θ lam : ℝ) : lam ^ 2 ≤ dispersionKernel θ lam := by
  have h₁ := sq_le_exp_add_exp_neg_sub_two (lam * Real.sin θ)
  have h₂ := sq_le_exp_add_exp_neg_sub_two (lam * Real.cos θ)
  have htrig := Real.sin_sq_add_cos_sq θ
  rw [dispersionKernel_apply, neg_mul, neg_mul]
  have hsum : (lam * Real.sin θ) ^ 2 + (lam * Real.cos θ) ^ 2 = lam ^ 2 := by
    calc
      (lam * Real.sin θ) ^ 2 + (lam * Real.cos θ) ^ 2
          = lam ^ 2 * (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by ring
      _ = lam ^ 2 := by rw [htrig, mul_one]
  linarith

/-- Nonnegativity of `dispersionKernel θ lam` for all `θ, lam : ℝ`. -/
theorem dispersionKernel_nonneg (θ lam : ℝ) : 0 ≤ dispersionKernel θ lam :=
  (sq_nonneg lam).trans (sq_le_dispersionKernel θ lam)

/-- Exponential profiles `ξ ↦ e^{λ ξ}` are eigenfunctions of `waveShiftOp θ` with eigenvalue
`dispersionKernel θ λ`. -/
theorem waveShiftOp_exp_mul (θ lam ξ : ℝ) :
    waveShiftOp θ (fun η ↦ Real.exp (lam * η)) ξ =
      dispersionKernel θ lam * Real.exp (lam * ξ) := by
  simp only [waveShiftOp_apply, dispersionKernel_apply]
  have h₁ :
      Real.exp (lam * (ξ + Real.sin θ)) =
        Real.exp (lam * Real.sin θ) * Real.exp (lam * ξ) := by
    rw [← Real.exp_add]; ring_nf
  have h₂ :
      Real.exp (lam * (ξ - Real.sin θ)) =
        Real.exp (-lam * Real.sin θ) * Real.exp (lam * ξ) := by
    rw [← Real.exp_add]; ring_nf
  have h₃ :
      Real.exp (lam * (ξ + Real.cos θ)) =
        Real.exp (lam * Real.cos θ) * Real.exp (lam * ξ) := by
    rw [← Real.exp_add]; ring_nf
  have h₄ :
      Real.exp (lam * (ξ - Real.cos θ)) =
        Real.exp (-lam * Real.cos θ) * Real.exp (lam * ξ) := by
    rw [← Real.exp_add]; ring_nf
  rw [h₁, h₂, h₃, h₄]
  ring

/-- Characteristic function `Δ_c(λ) = d₂ dispersionKernel θ λ - c λ + β S₀ - μ₂` obtained by
linearizing the infected wave equation at the disease-free equilibrium `(S₀, 0)`. -/
noncomputable def charFunc (P : SIRWaveParams) (θ c lam : ℝ) : ℝ :=
  P.d₂ * dispersionKernel θ lam - c * lam + P.β * P.s0 - P.μ₂

lemma charFunc_def (P : SIRWaveParams) (θ c : ℝ) :
    charFunc P θ c = fun lam ↦ P.d₂ * dispersionKernel θ lam - c * lam + P.β * P.s0 - P.μ₂ :=
  rfl

@[simp, grind =]
lemma charFunc_apply (P : SIRWaveParams) (θ c lam : ℝ) :
    charFunc P θ c lam = P.d₂ * dispersionKernel θ lam - c * lam + P.β * P.s0 - P.μ₂ :=
  rfl

lemma charFunc_zero (P : SIRWaveParams) (θ c : ℝ) :
    charFunc P θ c 0 = P.β * P.s0 - P.μ₂ := by
  rw [charFunc_apply, dispersionKernel_zero]
  ring

/-- When `1 < ℜ₀`, `Δ_c(0) = β S₀ - μ₂ > 0`. -/
theorem charFunc_zero_pos (P : SIRWaveParams) (θ c : ℝ) (hR : 1 < P.basicReprodNum) :
    0 < charFunc P θ c 0 := by
  rw [charFunc_zero]
  exact P.β_mul_s0_sub_μ₂_pos hR

/-- Continuity of `lam ↦ charFunc P θ c lam`. -/
theorem continuous_charFunc (P : SIRWaveParams) (θ c : ℝ) : Continuous (charFunc P θ c) := by
  rw [charFunc_def]
  exact ((((continuous_const.mul (continuous_dispersionKernel θ)).sub
    (continuous_const.mul continuous_id)).add continuous_const).sub continuous_const)

/-- Predicate stating that `I` solves the infected wave equation linearized at `(S₀, 0)`:
`c I'(ξ) = d₂ 𝔉[I](ξ) + β S₀ I(ξ) - μ₂ I(ξ)`. -/
def IsLinearizedWaveISolution (P : SIRWaveParams) (θ c : ℝ) (I : ℝ → ℝ) : Prop :=
  Differentiable ℝ I ∧
    ∀ ξ : ℝ, c * deriv I ξ = P.d₂ * waveShiftOp θ I ξ + P.β * P.s0 * I ξ - P.μ₂ * I ξ

lemma isLinearizedWaveISolution_def (P : SIRWaveParams) (θ c : ℝ) (I : ℝ → ℝ) :
    IsLinearizedWaveISolution P θ c I =
      (Differentiable ℝ I ∧
        ∀ ξ : ℝ, c * deriv I ξ = P.d₂ * waveShiftOp θ I ξ + P.β * P.s0 * I ξ - P.μ₂ * I ξ) :=
  rfl

@[simp, grind =]
lemma isLinearizedWaveISolution_iff (P : SIRWaveParams) (θ c : ℝ) (I : ℝ → ℝ) :
    IsLinearizedWaveISolution P θ c I ↔
      Differentiable ℝ I ∧
        ∀ ξ : ℝ, c * deriv I ξ = P.d₂ * waveShiftOp θ I ξ + P.β * P.s0 * I ξ - P.μ₂ * I ξ :=
  Iff.rfl

/-- Exact residual of `ξ ↦ e^{λ ξ}` in the linearized infected wave operator equals
`charFunc P θ c λ * e^{λ ξ}`. -/
theorem linearizedWaveResidual_exp (P : SIRWaveParams) (θ c lam ξ : ℝ) :
    P.d₂ * waveShiftOp θ (fun η ↦ Real.exp (lam * η)) ξ +
        P.β * P.s0 * Real.exp (lam * ξ) - P.μ₂ * Real.exp (lam * ξ) -
        c * deriv (fun η ↦ Real.exp (lam * η)) ξ =
      charFunc P θ c lam * Real.exp (lam * ξ) := by
  have hd : HasDerivAt (fun η : ℝ ↦ Real.exp (lam * η)) (lam * Real.exp (lam * ξ)) ξ := by
    have hlin : HasDerivAt (fun η : ℝ ↦ lam * η) lam ξ := by
      simpa using (hasDerivAt_id ξ).const_mul lam
    convert hlin.exp using 1
    ring
  rw [waveShiftOp_exp_mul, hd.deriv, charFunc_apply]
  ring

/-- The exponential ansatz `ξ ↦ e^{λ ξ}` solves the linearized infected wave equation if and only
if `λ` is a root of the characteristic function `charFunc P θ c`. -/
theorem isLinearizedWaveISolution_exp_iff (P : SIRWaveParams) (θ c lam : ℝ) :
    IsLinearizedWaveISolution P θ c (fun ξ ↦ Real.exp (lam * ξ)) ↔
      charFunc P θ c lam = 0 := by
  rw [isLinearizedWaveISolution_iff]
  have hdiff : Differentiable ℝ (fun ξ ↦ Real.exp (lam * ξ)) :=
    Real.differentiable_exp.comp (differentiable_id.const_mul lam)
  constructor
  · rintro ⟨_, heq⟩
    have hres := linearizedWaveResidual_exp P θ c lam 0
    have h0 := heq 0
    rw [mul_zero, Real.exp_zero] at hres h0
    linarith
  · intro hroot
    refine ⟨hdiff, fun ξ ↦ ?_⟩
    have hres := linearizedWaveResidual_exp P θ c lam ξ
    rw [hroot, zero_mul] at hres
    linarith

/-- First derivative of `lam ↦ dispersionKernel θ lam`. -/
theorem hasDerivAt_dispersionKernel (θ lam : ℝ) :
    HasDerivAt (dispersionKernel θ)
      (Real.sin θ * (Real.exp (lam * Real.sin θ) - Real.exp (-lam * Real.sin θ)) +
        Real.cos θ * (Real.exp (lam * Real.cos θ) - Real.exp (-lam * Real.cos θ))) lam := by
  rw [dispersionKernel_def]
  have h₁ : HasDerivAt (fun x : ℝ ↦ Real.exp (x * Real.sin θ))
      (Real.exp (lam * Real.sin θ) * Real.sin θ) lam := by
    have hlin : HasDerivAt (fun x : ℝ ↦ x * Real.sin θ) (Real.sin θ) lam := by
      simpa using (hasDerivAt_id lam).mul_const (Real.sin θ)
    exact hlin.exp
  have h₂ : HasDerivAt (fun x : ℝ ↦ Real.exp (-x * Real.sin θ))
      (Real.exp (-lam * Real.sin θ) * (-Real.sin θ)) lam := by
    have hlin : HasDerivAt (fun x : ℝ ↦ -x * Real.sin θ) (-Real.sin θ) lam := by
      simpa using ((hasDerivAt_id lam).neg).mul_const (Real.sin θ)
    exact hlin.exp
  have h₃ : HasDerivAt (fun x : ℝ ↦ Real.exp (x * Real.cos θ))
      (Real.exp (lam * Real.cos θ) * Real.cos θ) lam := by
    have hlin : HasDerivAt (fun x : ℝ ↦ x * Real.cos θ) (Real.cos θ) lam := by
      simpa using (hasDerivAt_id lam).mul_const (Real.cos θ)
    exact hlin.exp
  have h₄ : HasDerivAt (fun x : ℝ ↦ Real.exp (-x * Real.cos θ))
      (Real.exp (-lam * Real.cos θ) * (-Real.cos θ)) lam := by
    have hlin : HasDerivAt (fun x : ℝ ↦ -x * Real.cos θ) (-Real.cos θ) lam := by
      simpa using ((hasDerivAt_id lam).neg).mul_const (Real.cos θ)
    exact hlin.exp
  convert ((((h₁.add h₂).add h₃).add h₄).sub (hasDerivAt_const lam (4 : ℝ))) using 1
  ring

/-- First derivative of `lam ↦ charFunc P θ c lam` with respect to `lam`. -/
theorem hasDerivAt_charFunc (P : SIRWaveParams) (θ c lam : ℝ) :
    HasDerivAt (charFunc P θ c)
      (P.d₂ * (Real.sin θ * (Real.exp (lam * Real.sin θ) - Real.exp (-lam * Real.sin θ)) +
        Real.cos θ * (Real.exp (lam * Real.cos θ) - Real.exp (-lam * Real.cos θ))) - c) lam := by
  rw [charFunc_def]
  have hd := (hasDerivAt_dispersionKernel θ lam).const_mul P.d₂
  have hc_lin : HasDerivAt (fun x : ℝ ↦ c * x) c lam := by
    simpa using (hasDerivAt_id lam).const_mul c
  convert (((hd.sub hc_lin).add (hasDerivAt_const lam (P.β * P.s0))).sub
    (hasDerivAt_const lam P.μ₂)) using 1
  ring

/-- Closed-form expression for `deriv (charFunc P θ c) lam`. -/
theorem deriv_charFunc (P : SIRWaveParams) (θ c lam : ℝ) :
    deriv (charFunc P θ c) lam =
      P.d₂ * (Real.sin θ * (Real.exp (lam * Real.sin θ) - Real.exp (-lam * Real.sin θ)) +
        Real.cos θ * (Real.exp (lam * Real.cos θ) - Real.exp (-lam * Real.cos θ))) - c :=
  (hasDerivAt_charFunc P θ c lam).deriv

@[simp]
lemma deriv_charFunc_zero (P : SIRWaveParams) (θ c : ℝ) :
    deriv (charFunc P θ c) 0 = -c := by
  rw [deriv_charFunc]
  simp

/-- Second derivative of `lam ↦ charFunc P θ c lam` with respect to `lam`. -/
theorem hasDerivAt_deriv_charFunc (P : SIRWaveParams) (θ c lam : ℝ) :
    HasDerivAt (deriv (charFunc P θ c))
      (P.d₂ * (Real.sin θ ^ 2 * (Real.exp (lam * Real.sin θ) + Real.exp (-lam * Real.sin θ)) +
        Real.cos θ ^ 2 * (Real.exp (lam * Real.cos θ) + Real.exp (-lam * Real.cos θ)))) lam := by
  have hfun : deriv (charFunc P θ c) = fun x ↦
      P.d₂ * (Real.sin θ * (Real.exp (x * Real.sin θ) - Real.exp (-x * Real.sin θ)) +
        Real.cos θ * (Real.exp (x * Real.cos θ) - Real.exp (-x * Real.cos θ))) - c := by
    ext x
    exact deriv_charFunc P θ c x
  rw [hfun]
  have h₁ : HasDerivAt (fun x : ℝ ↦ Real.exp (x * Real.sin θ))
      (Real.exp (lam * Real.sin θ) * Real.sin θ) lam := by
    have hlin : HasDerivAt (fun x : ℝ ↦ x * Real.sin θ) (Real.sin θ) lam := by
      simpa using (hasDerivAt_id lam).mul_const (Real.sin θ)
    exact hlin.exp
  have h₂ : HasDerivAt (fun x : ℝ ↦ Real.exp (-x * Real.sin θ))
      (Real.exp (-lam * Real.sin θ) * (-Real.sin θ)) lam := by
    have hlin : HasDerivAt (fun x : ℝ ↦ -x * Real.sin θ) (-Real.sin θ) lam := by
      simpa using ((hasDerivAt_id lam).neg).mul_const (Real.sin θ)
    exact hlin.exp
  have h₃ : HasDerivAt (fun x : ℝ ↦ Real.exp (x * Real.cos θ))
      (Real.exp (lam * Real.cos θ) * Real.cos θ) lam := by
    have hlin : HasDerivAt (fun x : ℝ ↦ x * Real.cos θ) (Real.cos θ) lam := by
      simpa using (hasDerivAt_id lam).mul_const (Real.cos θ)
    exact hlin.exp
  have h₄ : HasDerivAt (fun x : ℝ ↦ Real.exp (-x * Real.cos θ))
      (Real.exp (-lam * Real.cos θ) * (-Real.cos θ)) lam := by
    have hlin : HasDerivAt (fun x : ℝ ↦ -x * Real.cos θ) (-Real.cos θ) lam := by
      simpa using ((hasDerivAt_id lam).neg).mul_const (Real.cos θ)
    exact hlin.exp
  have hinner := (((h₁.sub h₂).const_mul (Real.sin θ)).add ((h₃.sub h₄).const_mul (Real.cos θ)))
  convert ((hinner.const_mul P.d₂).sub (hasDerivAt_const lam c)) using 1
  ring

/-- Closed-form expression for the second derivative `deriv (deriv (charFunc P θ c)) lam`. -/
theorem deriv_deriv_charFunc (P : SIRWaveParams) (θ c lam : ℝ) :
    deriv (deriv (charFunc P θ c)) lam =
      P.d₂ * (Real.sin θ ^ 2 * (Real.exp (lam * Real.sin θ) + Real.exp (-lam * Real.sin θ)) +
        Real.cos θ ^ 2 * (Real.exp (lam * Real.cos θ) + Real.exp (-lam * Real.cos θ))) :=
  (hasDerivAt_deriv_charFunc P θ c lam).deriv

end Papers.arxiv_2602_16172
