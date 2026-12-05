module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuzhe Zhang, Qizhen Hong, Xiaoyong Wang,
   Quanhua Sun, "RAPRAL v1.0: RAdiation Prediction using RAy tracing and Line-by-line methods
   for hypersonic air flows", arXiv:2604.11856 (v1), https://arxiv.org/abs/2604.11856v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Order.Interval.Set.Basic
public import Papers.arxiv_2604_11856.Defs

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Ray-Tracing Radiative Transfer and Quadrature (`arXiv:2604.11856v1`)

Formalizes the three-dimensional ray-tracing radiative transfer solver and hemispherical radiative
heat flux integration from the radiative transfer module of RAPRAL (`arXiv:2604.11856v1`) under
standard Lean axioms:

1. **3D Fibonacci sphere LOS discretization**: axial coordinate `fibonacciW`, cylindrical radius
   `fibonacciR`, golden-angle azimuth `fibonacciAngle`, unit direction vector `fibonacciDirection`
   in `EuclideanSpace ℝ (Fin 3)`, and ray-node position `fibonacciNode`, together with unit-norm,
   node-distance, polar-endpoint, and axial-reflection symmetry theorems.
2. **Continuous RTE integrating-factor solution**: interval-integral optical thickness
   `opticalThickness` (nonnegativity, monotonicity, interval additivity) and integrating-factor
   intensity `rteIntensity` (`rteIntensity_at_start`, exact ODE derivative `rteIntensity_hasDerivAt`
   via the Fundamental Theorem of Calculus).
3. **Piecewise-linear emission segment marching & optically thin Taylor bound**: Johnston–Mazaheri
   exact segment weights `segmentAlpha`, `segmentBeta`, single-step `marchRaySegment`, multi-segment
   fold `marchRaySegments`, exact equivalence `rteIntensity_linear_eq_marchRaySegment` for linear
   emission and constant absorption, weight sum rule, nonnegativity, radiative-equilibrium
   preservation, counterexample `paperMarchRaySegment_counterexample` to the paper's swapped-weight
   update `paperMarchRaySegment`, and the cubic Taylor remainder bound
   `opticallyThinFactor_error_bound` for the optically thin approximation `opticallyThinFactor`.
4. **Hemispherical radiative heat flux quadrature, counterexample & exact repair**: continuous
   hemispherical flux `continuousHemisphericalFlux`, the paper's discrete formula
   `paperDiscreteHemisphericalFlux`, a formal counterexample showing
   `paperDiscreteHemisphericalFlux` produces `-2π I₀ < 0` when the exact flux is `π I₀ > 0`, and
   the repaired quadrature `repairedDiscreteHemisphericalFlux` with nonnegative solid-angle weights
   and exact constant-flux agreement on every `IsHemisphericalPartition`.

## Main declarations

* `Papers.arxiv_2604_11856.fibonacciW`, `Papers.arxiv_2604_11856.fibonacciR`,
  `Papers.arxiv_2604_11856.fibonacciAngle`, `Papers.arxiv_2604_11856.fibonacciDirection`,
  `Papers.arxiv_2604_11856.fibonacciNode`: 3D Fibonacci sphere LOS discretization and ray nodes,
  with `fibonacciNode_coords`, `fibonacciW_mem_Icc`, `norm_fibonacciDirection_eq_one`,
  `dist_fibonacciNode`, `fibonacciDirection_one`, `fibonacciDirection_last`, and `fibonacciW_symm`.
* `Papers.arxiv_2604_11856.opticalThickness`, `Papers.arxiv_2604_11856.rteIntensity`:
  optical thickness and integrating-factor RTE solution, with `opticalThickness_nonneg`,
  `opticalThickness_mono`, `opticalThickness_add`, `rteIntensity_at_start`, and
  `rteIntensity_hasDerivAt`.
* `Papers.arxiv_2604_11856.localOpticalThickness`, `Papers.arxiv_2604_11856.segmentAlpha`,
  `Papers.arxiv_2604_11856.segmentBeta`, `Papers.arxiv_2604_11856.marchRaySegment`,
  `Papers.arxiv_2604_11856.paperMarchRaySegment`, `Papers.arxiv_2604_11856.marchRaySegments`,
  `Papers.arxiv_2604_11856.opticallyThinFactor`, `Papers.arxiv_2604_11856.segmentAlphaThin`,
  `Papers.arxiv_2604_11856.segmentBetaThin`: piecewise-linear emission marching and optically
  thin expansion, with `rteIntensity_linear_eq_marchRaySegment`,
  `paperMarchRaySegment_counterexample`, `segmentAlpha_add_segmentBeta`, `segmentAlpha_nonneg`,
  `segmentBeta_nonneg`, `marchRaySegment_nonneg`, `marchRaySegment_equilibrium`,
  `marchRaySegments_nonneg`, `marchRaySegments_equilibrium`, `segmentAlphaThin_eq`, and
  `opticallyThinFactor_error_bound`.
* `Papers.arxiv_2604_11856.continuousHemisphericalFlux`,
  `Papers.arxiv_2604_11856.paperDiscreteHemisphericalFlux`,
  `Papers.arxiv_2604_11856.repairedDiscreteHemisphericalFlux`: continuous, paper discrete, and
  repaired discrete hemispherical radiative heat flux formulas, with
  `continuousHemisphericalFlux_const`, `paperDiscreteHemisphericalFlux_const`,
  `paperDiscreteHemisphericalFlux_counterexample`,
  `paperDiscreteHemisphericalFlux_counterexample_4x4`,
  `repairedDiscreteHemisphericalFlux_weight_nonneg`, `repairedDiscreteHemisphericalFlux_nonneg`,
  `repairedDiscreteHemisphericalFlux_const`, and
  `repairedDiscreteHemisphericalFlux_const_eq_continuous`.

## Source correspondence

* Section 2.2.3, Eqs. (54)–(55): `fibonacciW`, `fibonacciR`, `fibonacciAngle`, `fibonacciDirection`,
  `fibonacciNode`.
* Section 2.2.3, Eqs. (56)–(57): `opticalThickness`, `rteIntensity`.
* Section 2.2.3, Eqs. (58)–(65): `localOpticalThickness`, `segmentAlpha`, `segmentBeta`,
  `marchRaySegment`, `paperMarchRaySegment`, `marchRaySegments`, `opticallyThinFactor`,
  `segmentAlphaThin`, `segmentBetaThin`.
* Section 2.2.3, Eqs. (66)–(67): `continuousHemisphericalFlux`, `paperDiscreteHemisphericalFlux`,
  `repairedDiscreteHemisphericalFlux`.

## Formalization Notes

* Section 2.2.3, Eqs. (61)–(63) and Eq. (65) (`arXiv:2604.11856v1`): Eq. (62) writes the
  single-segment update as `I_{λ,i+1} = I_{λ,i} exp(-Δτ_{λ,i}) + α_{λ,i} j_{λ,i} + β_{λ,i}
  j_{λ,i+1}` with `α_{λ,i}` and `β_{λ,i}` as defined in Eq. (63), which transposes the upstream
  and downstream emission weights derived in Eq. (61) (and similarly in Eq. (65)). Specifically,
  `β_{λ,i}` multiplies the upstream emission `j_{λ,i}` and `α_{λ,i}` multiplies the downstream
  emission `j_{λ,i+1}` (`rteIntensity_linear_eq_marchRaySegment`,
  `paperMarchRaySegment_counterexample`).
* Section 2.2.3, Eqs. (66)–(67) (`arXiv:2604.11856v1`): the discretized hemispherical heat flux
  formula in Eq. (67) replaces the polar integral `\int_{\varphi_p}^{\varphi_{p+1}} \sin\varphi
  \cos\varphi \, d\varphi` with `(\cos\varphi_{p+1} - \cos\varphi_p)`, omitting the `\cos\varphi`
  projection factor and reversing the sign of the polar weight. For any positive constant
  directional intensity `I₀ > 0` on a hemispherical partition, Eq. (66) yields `π I₀ > 0`
  (`continuousHemisphericalFlux_const`), whereas Eq. (67) yields `-2π I₀ < 0`
  (`paperDiscreteHemisphericalFlux_const`, `paperDiscreteHemisphericalFlux_counterexample`).
  Replacing `(\cos\varphi_{p+1} - \cos\varphi_p)` with the exact antiderivative difference
  `(1/2)(\sin^2\varphi_{p+1} - \sin^2\varphi_p)` yields nonnegative weights
  (`repairedDiscreteHemisphericalFlux_weight_nonneg`) and exact agreement `π I₀`
  (`repairedDiscreteHemisphericalFlux_const`).
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2604_11856

/-! ### 1. 3D Fibonacci Sphere LOS Discretization -/

/-- Axial coordinate `w = 1 - 2 (i_LOS - 1) / (n_LOS - 1)` along the Fibonacci sphere axis. -/
noncomputable def fibonacciW (iLOS nLOS : ℕ) : ℝ :=
  1 - 2 * ((iLOS : ℝ) - 1) / ((nLOS : ℝ) - 1)

/-- Definitional unfolding of `fibonacciW`. -/
lemma fibonacciW_def (iLOS nLOS : ℕ) :
    fibonacciW iLOS nLOS = 1 - 2 * ((iLOS : ℝ) - 1) / ((nLOS : ℝ) - 1) :=
  rfl

/-- Simplification rule for `fibonacciW`. -/
@[simp, grind =]
lemma fibonacciW_apply (iLOS nLOS : ℕ) :
    fibonacciW iLOS nLOS = 1 - 2 * ((iLOS : ℝ) - 1) / ((nLOS : ℝ) - 1) :=
  rfl

/-- Cylindrical radius `r = (1 - w^2)^{1/2}` perpendicular to the Fibonacci sphere axis. -/
noncomputable def fibonacciR (iLOS nLOS : ℕ) : ℝ :=
  (1 - fibonacciW iLOS nLOS ^ 2) ^ ((1 : ℝ) / 2)

/-- Definitional unfolding of `fibonacciR`. -/
lemma fibonacciR_def (iLOS nLOS : ℕ) :
    fibonacciR iLOS nLOS = (1 - fibonacciW iLOS nLOS ^ 2) ^ ((1 : ℝ) / 2) :=
  rfl

/-- Simplification rule for `fibonacciR`. -/
@[simp, grind =]
lemma fibonacciR_apply (iLOS nLOS : ℕ) :
    fibonacciR iLOS nLOS = (1 - fibonacciW iLOS nLOS ^ 2) ^ ((1 : ℝ) / 2) :=
  rfl

/-- Golden-angle azimuth `a = (i_LOS - 1) (√5 - 1) π` for the `i_LOS`-th ray. -/
noncomputable def fibonacciAngle (iLOS : ℕ) : ℝ :=
  ((iLOS : ℝ) - 1) * (Real.sqrt 5 - 1) * Real.pi

/-- Definitional unfolding of `fibonacciAngle`. -/
lemma fibonacciAngle_def (iLOS : ℕ) :
    fibonacciAngle iLOS = ((iLOS : ℝ) - 1) * (Real.sqrt 5 - 1) * Real.pi :=
  rfl

/-- Simplification rule for `fibonacciAngle`. -/
@[simp, grind =]
lemma fibonacciAngle_apply (iLOS : ℕ) :
    fibonacciAngle iLOS = ((iLOS : ℝ) - 1) * (Real.sqrt 5 - 1) * Real.pi :=
  rfl

/-- Unit direction vector `(r cos a, w, r sin a)` of the `i_LOS`-th line of sight on the
Fibonacci sphere of `n_LOS` rays. -/
noncomputable def fibonacciDirection (iLOS nLOS : ℕ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[fibonacciR iLOS nLOS * Real.cos (fibonacciAngle iLOS),
    fibonacciW iLOS nLOS,
    fibonacciR iLOS nLOS * Real.sin (fibonacciAngle iLOS)]

/-- Definitional unfolding of `fibonacciDirection`. -/
lemma fibonacciDirection_def (iLOS nLOS : ℕ) :
    fibonacciDirection iLOS nLOS =
      !₂[fibonacciR iLOS nLOS * Real.cos (fibonacciAngle iLOS),
        fibonacciW iLOS nLOS,
        fibonacciR iLOS nLOS * Real.sin (fibonacciAngle iLOS)] :=
  rfl

/-- Simplification rule for `fibonacciDirection`. -/
@[simp, grind =]
lemma fibonacciDirection_apply (iLOS nLOS : ℕ) :
    fibonacciDirection iLOS nLOS =
      !₂[fibonacciR iLOS nLOS * Real.cos (fibonacciAngle iLOS),
        fibonacciW iLOS nLOS,
        fibonacciR iLOS nLOS * Real.sin (fibonacciAngle iLOS)] :=
  rfl

/-- Spatial coordinates `O + L d_i` of a node at distance `L` along the `i_LOS`-th Fibonacci
line of sight from target point `O`. -/
noncomputable def fibonacciNode (origin : EuclideanSpace ℝ (Fin 3))
    (iLOS nLOS : ℕ) (distL : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  origin + distL • fibonacciDirection iLOS nLOS

/-- Definitional unfolding of `fibonacciNode`. -/
lemma fibonacciNode_def (origin : EuclideanSpace ℝ (Fin 3))
    (iLOS nLOS : ℕ) (distL : ℝ) :
    fibonacciNode origin iLOS nLOS distL = origin + distL • fibonacciDirection iLOS nLOS :=
  rfl

/-- Simplification rule for `fibonacciNode`. -/
@[simp, grind =]
lemma fibonacciNode_apply (origin : EuclideanSpace ℝ (Fin 3))
    (iLOS nLOS : ℕ) (distL : ℝ) :
    fibonacciNode origin iLOS nLOS distL = origin + distL • fibonacciDirection iLOS nLOS :=
  rfl

/-- Cartesian coordinates of `fibonacciNode` along the three coordinate axes. -/
theorem fibonacciNode_coords (origin : EuclideanSpace ℝ (Fin 3))
    (iLOS nLOS : ℕ) (distL : ℝ) :
    fibonacciNode origin iLOS nLOS distL 0 =
      origin 0 + fibonacciR iLOS nLOS * Real.cos (fibonacciAngle iLOS) * distL ∧
    fibonacciNode origin iLOS nLOS distL 1 =
      origin 1 + fibonacciW iLOS nLOS * distL ∧
    fibonacciNode origin iLOS nLOS distL 2 =
      origin 2 + fibonacciR iLOS nLOS * Real.sin (fibonacciAngle iLOS) * distL := by
  rw [fibonacciNode_apply, fibonacciDirection_apply]
  refine ⟨?_, ?_, ?_⟩ <;> simp <;> ring

/-- For `1 ≤ iLOS ≤ nLOS` and `2 ≤ nLOS`, the axial coordinate `fibonacciW iLOS nLOS` lies in
`[-1, 1]`. -/
theorem fibonacciW_mem_Icc {iLOS nLOS : ℕ}
    (hi₁ : 1 ≤ iLOS) (hi₂ : iLOS ≤ nLOS) (hn : 2 ≤ nLOS) :
    fibonacciW iLOS nLOS ∈ Set.Icc (-1 : ℝ) 1 := by
  rw [fibonacciW_apply, Set.mem_Icc]
  have hi_real : (1 : ℝ) ≤ iLOS := by exact_mod_cast hi₁
  have hij_real : (iLOS : ℝ) ≤ nLOS := by exact_mod_cast hi₂
  have hn_real : (2 : ℝ) ≤ nLOS := by exact_mod_cast hn
  have hden_pos : (0 : ℝ) < (nLOS : ℝ) - 1 := by linarith
  have hfrac_nonneg : 0 ≤ ((iLOS : ℝ) - 1) / ((nLOS : ℝ) - 1) :=
    div_nonneg (by linarith) hden_pos.le
  have hfrac_le_one : ((iLOS : ℝ) - 1) / ((nLOS : ℝ) - 1) ≤ 1 :=
    (div_le_one hden_pos).mpr (by linarith)
  have hmul : 2 * ((iLOS : ℝ) - 1) / ((nLOS : ℝ) - 1) =
      2 * (((iLOS : ℝ) - 1) / ((nLOS : ℝ) - 1)) :=
    mul_div_assoc 2 ((iLOS : ℝ) - 1) ((nLOS : ℝ) - 1)
  rw [hmul]
  constructor <;> linarith

/-- Square of the cylindrical radius `fibonacciR` on the Fibonacci sphere. -/
lemma fibonacciR_sq {iLOS nLOS : ℕ}
    (hi₁ : 1 ≤ iLOS) (hi₂ : iLOS ≤ nLOS) (hn : 2 ≤ nLOS) :
    fibonacciR iLOS nLOS ^ 2 = 1 - fibonacciW iLOS nLOS ^ 2 := by
  rw [fibonacciR_apply, ← Real.sqrt_eq_rpow]
  have hw := fibonacciW_mem_Icc hi₁ hi₂ hn
  refine Real.sq_sqrt ?_
  nlinarith [hw.1, hw.2]

/-- Every valid Fibonacci sphere direction vector has unit Euclidean norm. -/
theorem norm_fibonacciDirection_eq_one {iLOS nLOS : ℕ}
    (hi₁ : 1 ≤ iLOS) (hi₂ : iLOS ≤ nLOS) (hn : 2 ≤ nLOS) :
    ‖fibonacciDirection iLOS nLOS‖ = 1 := by
  have hsq : ‖fibonacciDirection iLOS nLOS‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, fibonacciDirection_apply]
    simp only [Real.norm_eq_abs, sq_abs]
    change (fibonacciR iLOS nLOS * Real.cos (fibonacciAngle iLOS)) ^ 2 +
        fibonacciW iLOS nLOS ^ 2 +
        (fibonacciR iLOS nLOS * Real.sin (fibonacciAngle iLOS)) ^ 2 = 1
    have htrig :
        (fibonacciR iLOS nLOS * Real.cos (fibonacciAngle iLOS)) ^ 2 +
          fibonacciW iLOS nLOS ^ 2 +
          (fibonacciR iLOS nLOS * Real.sin (fibonacciAngle iLOS)) ^ 2 =
          fibonacciR iLOS nLOS ^ 2 *
            (Real.cos (fibonacciAngle iLOS) ^ 2 + Real.sin (fibonacciAngle iLOS) ^ 2) +
            fibonacciW iLOS nLOS ^ 2 := by
      ring
    rw [htrig, Real.cos_sq_add_sin_sq, mul_one, fibonacciR_sq hi₁ hi₂ hn]
    ring
  have hnorm_nonneg : 0 ≤ ‖fibonacciDirection iLOS nLOS‖ := norm_nonneg _
  nlinarith

/-- The Euclidean distance from `origin` to `fibonacciNode origin iLOS nLOS distL` is `|distL|`. -/
theorem dist_fibonacciNode (origin : EuclideanSpace ℝ (Fin 3))
    {iLOS nLOS : ℕ} (hi₁ : 1 ≤ iLOS) (hi₂ : iLOS ≤ nLOS) (hn : 2 ≤ nLOS)
    (distL : ℝ) :
    dist origin (fibonacciNode origin iLOS nLOS distL) = |distL| := by
  rw [fibonacciNode_apply, dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul,
    Real.norm_eq_abs, norm_fibonacciDirection_eq_one hi₁ hi₂ hn, mul_one]

/-- The first Fibonacci direction (`iLOS = 1`) points along the positive `y`-axis `(0, 1, 0)`. -/
theorem fibonacciDirection_one (nLOS : ℕ) :
    fibonacciDirection 1 nLOS = !₂[0, 1, 0] := by
  have hw : fibonacciW 1 nLOS = 1 := by
    rw [fibonacciW_apply]
    simp
  have hr : fibonacciR 1 nLOS = 0 := by
    rw [fibonacciR_apply, hw]
    norm_num
  have ha : fibonacciAngle 1 = 0 := by
    rw [fibonacciAngle_apply]
    simp
  rw [fibonacciDirection_apply, hw, hr, ha]
  simp

/-- The last Fibonacci direction (`iLOS = nLOS`, `2 ≤ nLOS`) points along the negative `y`-axis
`(0, -1, 0)`. -/
theorem fibonacciDirection_last {nLOS : ℕ} (hn : 2 ≤ nLOS) :
    fibonacciDirection nLOS nLOS = !₂[0, -1, 0] := by
  have hn_real : (2 : ℝ) ≤ nLOS := by exact_mod_cast hn
  have hden : (nLOS : ℝ) - 1 ≠ 0 := by linarith
  have hw : fibonacciW nLOS nLOS = -1 := by
    rw [fibonacciW_apply]
    field_simp [hden]
    ring
  have hr : fibonacciR nLOS nLOS = 0 := by
    rw [fibonacciR_apply, hw]
    norm_num
  rw [fibonacciDirection_apply, hw, hr]
  simp

/-- Axial reflection symmetry `w(n_LOS + 1 - i_LOS, n_LOS) = -w(i_LOS, n_LOS)` of the Fibonacci
sphere axial coordinate. -/
theorem fibonacciW_symm {iLOS nLOS : ℕ} (hi₂ : iLOS ≤ nLOS) (hn : 2 ≤ nLOS) :
    fibonacciW (nLOS + 1 - iLOS) nLOS = -fibonacciW iLOS nLOS := by
  rw [fibonacciW_apply, fibonacciW_apply]
  have hle : iLOS ≤ nLOS + 1 := Nat.le_succ_of_le hi₂
  have hcast : ((nLOS + 1 - iLOS : ℕ) : ℝ) = (nLOS : ℝ) + 1 - (iLOS : ℝ) := by
    rw [Nat.cast_sub hle, Nat.cast_add, Nat.cast_one]
  have hn_real : (2 : ℝ) ≤ nLOS := by exact_mod_cast hn
  have hden : (nLOS : ℝ) - 1 ≠ 0 := by linarith
  rw [hcast]
  field_simp [hden]
  ring

/-- Cylindrical radius symmetry `r(n_LOS + 1 - i_LOS, n_LOS) = r(i_LOS, n_LOS)`. -/
theorem fibonacciR_symm {iLOS nLOS : ℕ} (hi₂ : iLOS ≤ nLOS) (hn : 2 ≤ nLOS) :
    fibonacciR (nLOS + 1 - iLOS) nLOS = fibonacciR iLOS nLOS := by
  rw [fibonacciR_apply, fibonacciR_apply, fibonacciW_symm hi₂ hn, neg_sq]

/-! ### 2. Continuous RTE Integrating-Factor Solution -/

/-- Optical thickness `τ(s₀, s) = ∫_{s₀}^{s} κ(x) dx` along a line of sight. -/
noncomputable def opticalThickness (kappa : ℝ → ℝ) (s₀ s : ℝ) : ℝ :=
  ∫ x in s₀..s, kappa x

/-- Definitional unfolding of `opticalThickness`. -/
lemma opticalThickness_def (kappa : ℝ → ℝ) (s₀ s : ℝ) :
    opticalThickness kappa s₀ s = ∫ x in s₀..s, kappa x :=
  rfl

/-- Simplification rule for `opticalThickness`. -/
@[simp, grind =]
lemma opticalThickness_apply (kappa : ℝ → ℝ) (s₀ s : ℝ) :
    opticalThickness kappa s₀ s = ∫ x in s₀..s, kappa x :=
  rfl

/-- Zero-length optical thickness vanishes identically. -/
lemma opticalThickness_self (kappa : ℝ → ℝ) (s₀ : ℝ) :
    opticalThickness kappa s₀ s₀ = 0 := by
  rw [opticalThickness_apply]
  exact intervalIntegral.integral_same

/-- Nonnegativity of optical thickness for nonnegative absorption coefficient on `[s₀, s]`. -/
theorem opticalThickness_nonneg {kappa : ℝ → ℝ} {s₀ s : ℝ}
    (hs : s₀ ≤ s) (hkappa : ∀ x ∈ Set.Icc s₀ s, 0 ≤ kappa x) :
    0 ≤ opticalThickness kappa s₀ s := by
  rw [opticalThickness_apply]
  exact intervalIntegral.integral_nonneg hs hkappa

/-- Path additivity `τ(s₀, s₁) + τ(s₁, s₂) = τ(s₀, s₂)` of optical thickness. -/
theorem opticalThickness_add {kappa : ℝ → ℝ} {s₀ s₁ s₂ : ℝ}
    (h₁ : IntervalIntegrable kappa MeasureTheory.volume s₀ s₁)
    (h₂ : IntervalIntegrable kappa MeasureTheory.volume s₁ s₂) :
    opticalThickness kappa s₀ s₁ + opticalThickness kappa s₁ s₂ =
      opticalThickness kappa s₀ s₂ := by
  rw [opticalThickness_apply, opticalThickness_apply, opticalThickness_apply]
  exact intervalIntegral.integral_add_adjacent_intervals h₁ h₂

/-- Monotonicity of optical thickness along a line of sight for nonnegative absorption. -/
theorem opticalThickness_mono {kappa : ℝ → ℝ} {s₀ s₁ s₂ : ℝ}
    (hs₀ : s₀ ≤ s₁) (hs₁ : s₁ ≤ s₂)
    (hint : IntervalIntegrable kappa MeasureTheory.volume s₀ s₂)
    (hkappa : ∀ x ∈ Set.Icc s₁ s₂, 0 ≤ kappa x) :
    opticalThickness kappa s₀ s₁ ≤ opticalThickness kappa s₀ s₂ := by
  have h₁ : IntervalIntegrable kappa MeasureTheory.volume s₀ s₁ := by
    refine hint.mono_set ?_
    rw [Set.uIcc_of_le hs₀, Set.uIcc_of_le (hs₀.trans hs₁)]
    exact Set.Icc_subset_Icc_right hs₁
  have h₂ : IntervalIntegrable kappa MeasureTheory.volume s₁ s₂ := by
    refine hint.mono_set ?_
    rw [Set.uIcc_of_le hs₁, Set.uIcc_of_le (hs₀.trans hs₁)]
    exact Set.Icc_subset_Icc_left hs₀
  rw [← opticalThickness_add h₁ h₂]
  exact le_add_of_nonneg_right (opticalThickness_nonneg hs₁ hkappa)

/-- Integrating-factor solution `I(s)` of the radiative transfer equation along a ray from
initial coordinate `s₀` with boundary intensity `I₀`. -/
noncomputable def rteIntensity (j kappa : ℝ → ℝ) (s₀ I₀ s : ℝ) : ℝ :=
  I₀ * Real.exp (-opticalThickness kappa s₀ s) +
    ∫ x in s₀..s, j x * Real.exp (-(opticalThickness kappa s₀ s - opticalThickness kappa s₀ x))

/-- Definitional unfolding of `rteIntensity`. -/
lemma rteIntensity_def (j kappa : ℝ → ℝ) (s₀ I₀ s : ℝ) :
    rteIntensity j kappa s₀ I₀ s =
      I₀ * Real.exp (-opticalThickness kappa s₀ s) +
        ∫ x in s₀..s,
          j x * Real.exp (-(opticalThickness kappa s₀ s - opticalThickness kappa s₀ x)) :=
  rfl

/-- Simplification rule for `rteIntensity`. -/
@[simp, grind =]
lemma rteIntensity_apply (j kappa : ℝ → ℝ) (s₀ I₀ s : ℝ) :
    rteIntensity j kappa s₀ I₀ s =
      I₀ * Real.exp (-opticalThickness kappa s₀ s) +
        ∫ x in s₀..s,
          j x * Real.exp (-(opticalThickness kappa s₀ s - opticalThickness kappa s₀ x)) :=
  rfl

/-- At the starting coordinate `s₀`, the integrating-factor solution equals `I₀`. -/
theorem rteIntensity_at_start (j kappa : ℝ → ℝ) (s₀ I₀ : ℝ) :
    rteIntensity j kappa s₀ I₀ s₀ = I₀ := by
  rw [rteIntensity_apply, opticalThickness_self, intervalIntegral.integral_same]
  simp

/-- For continuous emission `j` and absorption `kappa`, `rteIntensity j kappa s₀ I₀` satisfies the
ordinary differential equation `dI/ds = j(s) - κ(s) I(s)` everywhere on `ℝ`. -/
theorem rteIntensity_hasDerivAt {j kappa : ℝ → ℝ}
    (hj : Continuous j) (hkappa : Continuous kappa) (s₀ I₀ s : ℝ) :
    HasDerivAt (rteIntensity j kappa s₀ I₀)
      (j s - kappa s * rteIntensity j kappa s₀ I₀ s) s := by
  let tau : ℝ → ℝ := opticalThickness kappa s₀
  have htau_deriv : ∀ t : ℝ, HasDerivAt tau (kappa t) t := fun t =>
    intervalIntegral.integral_hasDerivAt_right
      (hkappa.intervalIntegrable s₀ t)
      (hkappa.stronglyMeasurableAtFilter MeasureTheory.volume (nhds t))
      hkappa.continuousAt
  have htau_cont : Continuous tau :=
    continuous_iff_continuousAt.mpr fun t => (htau_deriv t).continuousAt
  let F : ℝ → ℝ := fun t => I₀ + ∫ x in s₀..t, j x * Real.exp (tau x)
  have hg_cont : Continuous (fun x => j x * Real.exp (tau x)) :=
    hj.mul (Real.continuous_exp.comp htau_cont)
  have hF_deriv : HasDerivAt F (j s * Real.exp (tau s)) s := by
    have hint := intervalIntegral.integral_hasDerivAt_right
      (hg_cont.intervalIntegrable s₀ s)
      (hg_cont.stronglyMeasurableAtFilter MeasureTheory.volume (nhds s))
      hg_cont.continuousAt
    simpa [F] using hint.const_add I₀
  let G : ℝ → ℝ := fun t => Real.exp (-tau t)
  have hG_deriv : HasDerivAt G (Real.exp (-tau s) * (-kappa s)) s :=
    (htau_deriv s).neg.exp
  have h_eq : ∀ t : ℝ, rteIntensity j kappa s₀ I₀ t = F t * G t := by
    intro t
    have hint :
        (∫ x in s₀..t, j x * Real.exp (-(tau t - tau x))) =
          (∫ x in s₀..t, j x * Real.exp (tau x)) * Real.exp (-tau t) := by
      rw [← intervalIntegral.integral_mul_const]
      refine intervalIntegral.integral_congr fun x _ => ?_
      rw [neg_sub, sub_eq_add_neg, Real.exp_add]
      ring
    change I₀ * Real.exp (-tau t) +
        ∫ x in s₀..t, j x * Real.exp (-(tau t - tau x)) =
      (I₀ + ∫ x in s₀..t, j x * Real.exp (tau x)) * Real.exp (-tau t)
    rw [hint]
    ring
  have hprod := (hF_deriv.mul hG_deriv).congr_of_eventuallyEq (Filter.Eventually.of_forall h_eq)
  have hderiv_eq :
      j s * Real.exp (tau s) * G s + F s * (Real.exp (-tau s) * (-kappa s)) =
        j s - kappa s * rteIntensity j kappa s₀ I₀ s := by
    rw [h_eq s]
    dsimp [G]
    have hexp : Real.exp (tau s) * Real.exp (-tau s) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    calc
      j s * Real.exp (tau s) * Real.exp (-tau s) +
          F s * (Real.exp (-tau s) * (-kappa s))
          = j s * (Real.exp (tau s) * Real.exp (-tau s)) -
              kappa s * (F s * Real.exp (-tau s)) := by ring
      _ = j s - kappa s * (F s * Real.exp (-tau s)) := by rw [hexp, mul_one]
  rwa [hderiv_eq] at hprod

/-! ### 3. Piecewise-Linear Emission Segment Marching and Optically Thin Taylor Bound -/

/-- Local optical thickness `Δτ_i = κ_i Δs` of a ray segment. -/
def localOpticalThickness (seg : RaySegment) : ℝ :=
  seg.kappa * seg.length

/-- Definitional unfolding of `localOpticalThickness`. -/
lemma localOpticalThickness_def (seg : RaySegment) :
    localOpticalThickness seg = seg.kappa * seg.length :=
  rfl

/-- Simplification rule for `localOpticalThickness`. -/
@[simp, grind =]
lemma localOpticalThickness_apply (seg : RaySegment) :
    localOpticalThickness seg = seg.kappa * seg.length :=
  rfl

/-- Johnston–Mazaheri upstream emission quadrature weight `α_i` for a ray segment. -/
noncomputable def segmentAlpha (seg : RaySegment) : ℝ :=
  (1 / seg.kappa) *
    (1 - (1 - Real.exp (-localOpticalThickness seg)) / localOpticalThickness seg)

/-- Definitional unfolding of `segmentAlpha`. -/
lemma segmentAlpha_def (seg : RaySegment) :
    segmentAlpha seg =
      (1 / seg.kappa) *
        (1 - (1 - Real.exp (-localOpticalThickness seg)) / localOpticalThickness seg) :=
  rfl

/-- Simplification rule for `segmentAlpha`. -/
@[simp, grind =]
lemma segmentAlpha_apply (seg : RaySegment) :
    segmentAlpha seg =
      (1 / seg.kappa) *
        (1 - (1 - Real.exp (-localOpticalThickness seg)) / localOpticalThickness seg) :=
  rfl

/-- Johnston–Mazaheri downstream emission quadrature weight `β_i` for a ray segment. -/
noncomputable def segmentBeta (seg : RaySegment) : ℝ :=
  (1 / seg.kappa) *
    ((1 - Real.exp (-localOpticalThickness seg)) / localOpticalThickness seg -
      Real.exp (-localOpticalThickness seg))

/-- Definitional unfolding of `segmentBeta`. -/
lemma segmentBeta_def (seg : RaySegment) :
    segmentBeta seg =
      (1 / seg.kappa) *
        ((1 - Real.exp (-localOpticalThickness seg)) / localOpticalThickness seg -
          Real.exp (-localOpticalThickness seg)) :=
  rfl

/-- Simplification rule for `segmentBeta`. -/
@[simp, grind =]
lemma segmentBeta_apply (seg : RaySegment) :
    segmentBeta seg =
      (1 / seg.kappa) *
        ((1 - Real.exp (-localOpticalThickness seg)) / localOpticalThickness seg -
          Real.exp (-localOpticalThickness seg)) :=
  rfl

/-- Exact single-segment ray-marching update
`I_{i+1} = I_i exp(-Δτ_i) + β_i j_i + α_i j_{i+1}`. -/
noncomputable def marchRaySegment (seg : RaySegment) (iIn : ℝ) : ℝ :=
  iIn * Real.exp (-localOpticalThickness seg) +
    segmentBeta seg * seg.jStart + segmentAlpha seg * seg.jEnd

/-- Definitional unfolding of `marchRaySegment`. -/
lemma marchRaySegment_def (seg : RaySegment) (iIn : ℝ) :
    marchRaySegment seg iIn =
      iIn * Real.exp (-localOpticalThickness seg) +
        segmentBeta seg * seg.jStart + segmentAlpha seg * seg.jEnd :=
  rfl

/-- Simplification rule for `marchRaySegment`. -/
@[simp, grind =]
lemma marchRaySegment_apply (seg : RaySegment) (iIn : ℝ) :
    marchRaySegment seg iIn =
      iIn * Real.exp (-localOpticalThickness seg) +
        segmentBeta seg * seg.jStart + segmentAlpha seg * seg.jEnd :=
  rfl

/-- Paper single-segment ray-marching update with `α_i` and `β_i` swapped. -/
noncomputable def paperMarchRaySegment (seg : RaySegment) (iIn : ℝ) : ℝ :=
  iIn * Real.exp (-localOpticalThickness seg) +
    segmentAlpha seg * seg.jStart + segmentBeta seg * seg.jEnd

/-- Definitional unfolding of `paperMarchRaySegment`. -/
lemma paperMarchRaySegment_def (seg : RaySegment) (iIn : ℝ) :
    paperMarchRaySegment seg iIn =
      iIn * Real.exp (-localOpticalThickness seg) +
        segmentAlpha seg * seg.jStart + segmentBeta seg * seg.jEnd :=
  rfl

/-- Simplification rule for `paperMarchRaySegment`. -/
@[simp, grind =]
lemma paperMarchRaySegment_apply (seg : RaySegment) (iIn : ℝ) :
    paperMarchRaySegment seg iIn =
      iIn * Real.exp (-localOpticalThickness seg) +
        segmentAlpha seg * seg.jStart + segmentBeta seg * seg.jEnd :=
  rfl

/-- Multi-segment sequential ray-marching fold along a list of adjacent LOS segments. -/
noncomputable def marchRaySegments (segments : List RaySegment) (iIn : ℝ) : ℝ :=
  segments.foldl (fun acc seg => marchRaySegment seg acc) iIn

/-- Definitional unfolding of `marchRaySegments`. -/
lemma marchRaySegments_def (segments : List RaySegment) (iIn : ℝ) :
    marchRaySegments segments iIn =
      segments.foldl (fun acc seg => marchRaySegment seg acc) iIn :=
  rfl

/-- Simplification rule for `marchRaySegments`. -/
@[simp, grind =]
lemma marchRaySegments_apply (segments : List RaySegment) (iIn : ℝ) :
    marchRaySegments segments iIn =
      segments.foldl (fun acc seg => marchRaySegment seg acc) iIn :=
  rfl

/-- Exact equivalence between the continuous integrating-factor RTE solution with constant
absorption `seg.kappa` and linearly varying emission `[seg.jStart, seg.jEnd]` and the discrete
Johnston–Mazaheri marching step `marchRaySegment`. -/
theorem rteIntensity_linear_eq_marchRaySegment
    (seg : RaySegment) (iIn : ℝ)
    (hkappa : seg.kappa ≠ 0) (hs : seg.sStart ≠ seg.sEnd) :
    rteIntensity
        (fun s => seg.jStart + ((seg.jEnd - seg.jStart) / seg.length) * (s - seg.sStart))
        (fun _ => seg.kappa) seg.sStart iIn seg.sEnd =
      marchRaySegment seg iIn := by
  have htau : ∀ x : ℝ,
      opticalThickness (fun _ => seg.kappa) seg.sStart x = seg.kappa * (x - seg.sStart) := by
    intro x
    rw [opticalThickness_apply, intervalIntegral.integral_const, smul_eq_mul, mul_comm]
  have htau_end :
      opticalThickness (fun _ => seg.kappa) seg.sStart seg.sEnd = localOpticalThickness seg := by
    rw [htau, localOpticalThickness_apply, raySegment_length_apply]
  let m : ℝ := (seg.jEnd - seg.jStart) / seg.length
  let F : ℝ → ℝ := fun x =>
    ((seg.jStart + m * (x - seg.sStart)) / seg.kappa - m / seg.kappa ^ 2) *
      Real.exp (-seg.kappa * (seg.sEnd - x))
  have hF_deriv : ∀ x ∈ Set.uIcc seg.sStart seg.sEnd,
      HasDerivAt F
        ((seg.jStart + m * (x - seg.sStart)) * Real.exp (-seg.kappa * (seg.sEnd - x))) x := by
    intro x _
    have hlin : HasDerivAt
        (fun y => (seg.jStart + m * (y - seg.sStart)) / seg.kappa - m / seg.kappa ^ 2)
        (m / seg.kappa) x := by
      have h1 : HasDerivAt (fun y => seg.jStart + m * (y - seg.sStart)) m x := by
        simpa using ((hasDerivAt_id x).sub_const seg.sStart |>.const_mul m).const_add seg.jStart
      exact (h1.div_const seg.kappa).sub_const (m / seg.kappa ^ 2)
    have hexp : HasDerivAt
        (fun y => Real.exp (-seg.kappa * (seg.sEnd - y)))
        (Real.exp (-seg.kappa * (seg.sEnd - x)) * seg.kappa) x := by
      have harg : HasDerivAt (fun y => -seg.kappa * (seg.sEnd - y)) seg.kappa x := by
        simpa using ((hasDerivAt_const x seg.sEnd).sub (hasDerivAt_id x)).const_mul (-seg.kappa)
      exact harg.exp
    have hprod := hlin.mul hexp
    have hsimp :
        (m / seg.kappa) * Real.exp (-seg.kappa * (seg.sEnd - x)) +
          ((seg.jStart + m * (x - seg.sStart)) / seg.kappa - m / seg.kappa ^ 2) *
            (Real.exp (-seg.kappa * (seg.sEnd - x)) * seg.kappa) =
          (seg.jStart + m * (x - seg.sStart)) * Real.exp (-seg.kappa * (seg.sEnd - x)) := by
      field_simp [hkappa]
      ring
    rwa [hsimp] at hprod
  have hint_cont : Continuous
      (fun x => (seg.jStart + m * (x - seg.sStart)) * Real.exp (-seg.kappa * (seg.sEnd - x))) := by
    fun_prop
  have hint_eq :
      (∫ x in seg.sStart..seg.sEnd,
        (seg.jStart + m * (x - seg.sStart)) * Real.exp (-seg.kappa * (seg.sEnd - x))) =
        F seg.sEnd - F seg.sStart :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv
      (hint_cont.intervalIntegrable seg.sStart seg.sEnd)
  rw [rteIntensity_apply]
  have hcongr :
      (∫ x in seg.sStart..seg.sEnd,
        (seg.jStart + ((seg.jEnd - seg.jStart) / seg.length) * (x - seg.sStart)) *
          Real.exp (-(opticalThickness (fun _ => seg.kappa) seg.sStart seg.sEnd -
            opticalThickness (fun _ => seg.kappa) seg.sStart x))) =
        ∫ x in seg.sStart..seg.sEnd,
          (seg.jStart + m * (x - seg.sStart)) * Real.exp (-seg.kappa * (seg.sEnd - x)) := by
    refine intervalIntegral.integral_congr fun x _ => ?_
    rw [htau seg.sEnd, htau x]
    have harg : -(seg.kappa * (seg.sEnd - seg.sStart) - seg.kappa * (x - seg.sStart)) =
        -seg.kappa * (seg.sEnd - x) := by
      ring
    rw [harg]
  rw [hcongr, hint_eq, htau_end, marchRaySegment_apply]
  have hsub_eq : F seg.sEnd - F seg.sStart =
      segmentBeta seg * seg.jStart + segmentAlpha seg * seg.jEnd := by
    have hexp_end : Real.exp (-seg.kappa * (seg.sEnd - seg.sEnd)) = 1 := by
      simp
    have hexp_start :
        Real.exp (-seg.kappa * (seg.sEnd - seg.sStart)) =
          Real.exp (-localOpticalThickness seg) := by
      rw [localOpticalThickness_apply, raySegment_length_apply, neg_mul]
    rw [segmentAlpha_apply, segmentBeta_apply]
    dsimp [F, m]
    rw [hexp_end, hexp_start, localOpticalThickness_apply, raySegment_length_apply]
    generalize Real.exp (-(seg.kappa * (seg.sEnd - seg.sStart))) = E
    have hs_diff : seg.sEnd - seg.sStart ≠ 0 := sub_ne_zero.mpr hs.symm
    field_simp [hkappa, hs_diff]
    ring
  rw [hsub_eq]
  ring

/-- Counterexample showing that `paperMarchRaySegment` disagrees with the exact integrating-factor
RTE solution on `{ sStart := 0, sEnd := 1, kappa := 1, jStart := 1, jEnd := 0 }`. -/
theorem paperMarchRaySegment_counterexample :
    let seg : RaySegment := { sStart := 0, sEnd := 1, kappa := 1, jStart := 1, jEnd := 0 }
    paperMarchRaySegment seg 0 ≠
      rteIntensity
        (fun s => seg.jStart + ((seg.jEnd - seg.jStart) / seg.length) * (s - seg.sStart))
        (fun _ => seg.kappa) seg.sStart 0 seg.sEnd := by
  intro seg
  have hrte :
      rteIntensity
          (fun s => seg.jStart + ((seg.jEnd - seg.jStart) / seg.length) * (s - seg.sStart))
          (fun _ => seg.kappa) seg.sStart 0 seg.sEnd =
        marchRaySegment seg 0 :=
    rteIntensity_linear_eq_marchRaySegment seg 0 (by norm_num) (by norm_num)
  rw [hrte, paperMarchRaySegment_apply, marchRaySegment_apply]
  have hlen : seg.length = 1 := by
    dsimp [seg]
    norm_num
  have hdtau : localOpticalThickness seg = 1 := by
    rw [localOpticalThickness_apply, hlen]
    dsimp [seg]
    norm_num
  have halpha : segmentAlpha seg = Real.exp (-1) := by
    rw [segmentAlpha_apply, hdtau]
    dsimp [seg]
    ring
  have hbeta : segmentBeta seg = 1 - 2 * Real.exp (-1) := by
    rw [segmentBeta_apply, hdtau]
    dsimp [seg]
    ring
  rw [halpha, hbeta]
  dsimp [seg]
  have hexp_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have hexp_lt : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hinv : 1 < 3 * Real.exp (-1) := by
    rw [Real.exp_neg]
    exact (lt_mul_inv_iff₀ hexp_pos).mpr (by linarith)
  linarith

/-- Sum identity `α_i + β_i = (1 - exp(-Δτ_i)) / κ_i` for the Johnston–Mazaheri weights. -/
theorem segmentAlpha_add_segmentBeta (seg : RaySegment) :
    segmentAlpha seg + segmentBeta seg =
      (1 - Real.exp (-localOpticalThickness seg)) / seg.kappa := by
  rw [segmentAlpha_apply, segmentBeta_apply]
  ring

/-- Nonnegativity of the upstream segment weight `segmentAlpha` for nonnegative absorption and
positive segment length. -/
theorem segmentAlpha_nonneg {seg : RaySegment}
    (hkappa : 0 ≤ seg.kappa) (hlen : 0 < seg.length) :
    0 ≤ segmentAlpha seg := by
  rw [segmentAlpha_apply]
  by_cases hk : seg.kappa = 0
  · simp [hk]
  · have hk_pos : 0 < seg.kappa := lt_of_le_of_ne hkappa (Ne.symm hk)
    have hdtau_pos : 0 < localOpticalThickness seg := by
      rw [localOpticalThickness_apply]
      exact mul_pos hk_pos hlen
    have hexp : 1 - Real.exp (-localOpticalThickness seg) ≤ localOpticalThickness seg := by
      linarith [Real.add_one_le_exp (-localOpticalThickness seg)]
    have hdiv : (1 - Real.exp (-localOpticalThickness seg)) / localOpticalThickness seg ≤ 1 :=
      (div_le_one hdtau_pos).mpr hexp
    exact mul_nonneg (one_div_nonneg.mpr hkappa) (sub_nonneg.mpr hdiv)

/-- Nonnegativity of the downstream segment weight `segmentBeta` for nonnegative absorption and
positive segment length. -/
theorem segmentBeta_nonneg {seg : RaySegment}
    (hkappa : 0 ≤ seg.kappa) (hlen : 0 < seg.length) :
    0 ≤ segmentBeta seg := by
  rw [segmentBeta_apply]
  by_cases hk : seg.kappa = 0
  · simp [hk]
  · have hk_pos : 0 < seg.kappa := lt_of_le_of_ne hkappa (Ne.symm hk)
    have hdtau_pos : 0 < localOpticalThickness seg := by
      rw [localOpticalThickness_apply]
      exact mul_pos hk_pos hlen
    have h1 : localOpticalThickness seg + 1 ≤ Real.exp (localOpticalThickness seg) :=
      Real.add_one_le_exp (localOpticalThickness seg)
    have h2 :
        (localOpticalThickness seg + 1) * Real.exp (-localOpticalThickness seg) ≤
          Real.exp (localOpticalThickness seg) * Real.exp (-localOpticalThickness seg) :=
      mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    have hexp_prod :
        Real.exp (localOpticalThickness seg) * Real.exp (-localOpticalThickness seg) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    rw [hexp_prod] at h2
    have h3 :
        localOpticalThickness seg * Real.exp (-localOpticalThickness seg) ≤
          1 - Real.exp (-localOpticalThickness seg) := by
      linarith
    have h4 :
        Real.exp (-localOpticalThickness seg) ≤
          (1 - Real.exp (-localOpticalThickness seg)) / localOpticalThickness seg :=
      (le_div_iff₀ hdtau_pos).mpr (by linarith)
    exact mul_nonneg (one_div_nonneg.mpr hkappa) (sub_nonneg.mpr h4)

/-- Nonnegativity preservation of a single ray-marching step `marchRaySegment`. -/
theorem marchRaySegment_nonneg {seg : RaySegment} {iIn : ℝ}
    (hkappa : 0 ≤ seg.kappa) (hlen : 0 < seg.length)
    (hjS : 0 ≤ seg.jStart) (hjE : 0 ≤ seg.jEnd) (hI : 0 ≤ iIn) :
    0 ≤ marchRaySegment seg iIn := by
  rw [marchRaySegment_apply]
  have halpha := segmentAlpha_nonneg hkappa hlen
  have hbeta := segmentBeta_nonneg hkappa hlen
  positivity

/-- Radiative equilibrium preservation: under constant Kirchhoff emission `j = κ B` and incoming
blackbody intensity `B`, `marchRaySegment` preserves `B`. -/
theorem marchRaySegment_equilibrium (seg : RaySegment) (blackbody : ℝ)
    (hjS : seg.jStart = seg.kappa * blackbody)
    (hjE : seg.jEnd = seg.kappa * blackbody) :
    marchRaySegment seg blackbody = blackbody := by
  rw [marchRaySegment_apply, hjS, hjE]
  have hsum :
      segmentBeta seg * (seg.kappa * blackbody) +
        segmentAlpha seg * (seg.kappa * blackbody) =
        (segmentAlpha seg + segmentBeta seg) * seg.kappa * blackbody := by
    ring
  rw [add_assoc, hsum, segmentAlpha_add_segmentBeta]
  by_cases hk : seg.kappa = 0
  · simp [hk, localOpticalThickness_apply]
  · field_simp [hk]
    ring

/-- Multi-segment nonnegativity preservation for `marchRaySegments`. -/
theorem marchRaySegments_nonneg (segments : List RaySegment) {iIn : ℝ}
    (hI : 0 ≤ iIn)
    (hsegs : ∀ seg ∈ segments,
      0 ≤ seg.kappa ∧ 0 < seg.length ∧ 0 ≤ seg.jStart ∧ 0 ≤ seg.jEnd) :
    0 ≤ marchRaySegments segments iIn := by
  induction segments generalizing iIn with
  | nil =>
      simpa [marchRaySegments_apply] using hI
  | cons seg rest ih =>
      rw [marchRaySegments_apply, List.foldl_cons, ← marchRaySegments_apply]
      have hseg := hsegs seg (List.mem_cons.mpr (Or.inl rfl))
      have hstep : 0 ≤ marchRaySegment seg iIn :=
        marchRaySegment_nonneg hseg.1 hseg.2.1 hseg.2.2.1 hseg.2.2.2 hI
      exact ih hstep (fun s hs => hsegs s (List.mem_cons.mpr (Or.inr hs)))

/-- Multi-segment radiative-equilibrium preservation for `marchRaySegments`. -/
theorem marchRaySegments_equilibrium (segments : List RaySegment) (blackbody : ℝ)
    (hsegs : ∀ seg ∈ segments,
      seg.jStart = seg.kappa * blackbody ∧ seg.jEnd = seg.kappa * blackbody) :
    marchRaySegments segments blackbody = blackbody := by
  induction segments with
  | nil =>
      simp [marchRaySegments_apply]
  | cons seg rest ih =>
      rw [marchRaySegments_apply, List.foldl_cons, ← marchRaySegments_apply]
      have hseg := hsegs seg (List.mem_cons.mpr (Or.inl rfl))
      rw [marchRaySegment_equilibrium seg blackbody hseg.1 hseg.2]
      exact ih (fun s hs => hsegs s (List.mem_cons.mpr (Or.inr hs)))

/-- Second-order Taylor approximation `f(Δτ) = 1 - Δτ / 2 + Δτ^2 / 6` to `(1 - exp(-Δτ)) / Δτ`
in the optically thin limit. -/
noncomputable def opticallyThinFactor (dtau : ℝ) : ℝ :=
  1 - dtau / 2 + dtau ^ 2 / 6

/-- Definitional unfolding of `opticallyThinFactor`. -/
lemma opticallyThinFactor_def (dtau : ℝ) :
    opticallyThinFactor dtau = 1 - dtau / 2 + dtau ^ 2 / 6 :=
  rfl

/-- Simplification rule for `opticallyThinFactor`. -/
@[simp, grind =]
lemma opticallyThinFactor_apply (dtau : ℝ) :
    opticallyThinFactor dtau = 1 - dtau / 2 + dtau ^ 2 / 6 :=
  rfl

/-- Optically thin approximation to the upstream segment weight `segmentAlpha`. -/
noncomputable def segmentAlphaThin (seg : RaySegment) : ℝ :=
  (1 / seg.kappa) * (1 - opticallyThinFactor (localOpticalThickness seg))

/-- Definitional unfolding of `segmentAlphaThin`. -/
lemma segmentAlphaThin_def (seg : RaySegment) :
    segmentAlphaThin seg =
      (1 / seg.kappa) * (1 - opticallyThinFactor (localOpticalThickness seg)) :=
  rfl

/-- Simplification rule for `segmentAlphaThin`. -/
@[simp, grind =]
lemma segmentAlphaThin_apply (seg : RaySegment) :
    segmentAlphaThin seg =
      (1 / seg.kappa) * (1 - opticallyThinFactor (localOpticalThickness seg)) :=
  rfl

/-- Optically thin approximation to the downstream segment weight `segmentBeta`. -/
noncomputable def segmentBetaThin (seg : RaySegment) : ℝ :=
  (1 / seg.kappa) *
    (opticallyThinFactor (localOpticalThickness seg) - Real.exp (-localOpticalThickness seg))

/-- Definitional unfolding of `segmentBetaThin`. -/
lemma segmentBetaThin_def (seg : RaySegment) :
    segmentBetaThin seg =
      (1 / seg.kappa) *
        (opticallyThinFactor (localOpticalThickness seg) - Real.exp (-localOpticalThickness seg)) :=
  rfl

/-- Simplification rule for `segmentBetaThin`. -/
@[simp, grind =]
lemma segmentBetaThin_apply (seg : RaySegment) :
    segmentBetaThin seg =
      (1 / seg.kappa) *
        (opticallyThinFactor (localOpticalThickness seg) - Real.exp (-localOpticalThickness seg)) :=
  rfl

/-- Closed-form algebraic cancellation of `1 / seg.kappa` in `segmentAlphaThin`. -/
theorem segmentAlphaThin_eq {seg : RaySegment} (hkappa : seg.kappa ≠ 0) :
    segmentAlphaThin seg = (seg.length / 2) * (1 - localOpticalThickness seg / 3) := by
  rw [segmentAlphaThin_apply, opticallyThinFactor_apply, localOpticalThickness_apply]
  field_simp [hkappa]
  ring

private lemma nonneg_of_hasDerivAt_nonneg {f f' : ℝ → ℝ}
    (hf : ∀ x, HasDerivAt f (f' x) x) (h0 : f 0 = 0)
    (hderiv : ∀ x, 0 ≤ x → 0 ≤ f' x) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ f x := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · exact h0.symm.le
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' hx_pos
      (fun y _ => (hf y).continuousAt.continuousWithinAt) (fun y _ => hf y)
    rw [h0, sub_zero, sub_zero, eq_div_iff hx_pos.ne'] at hslope
    rw [← hslope]
    exact mul_nonneg (hderiv c hc.1.le) hx

/-- Exact cubic remainder bound `|(1 - exp(-Δτ)) / Δτ - (1 - Δτ / 2 + Δτ^2 / 6)| ≤ Δτ^3 / 24`
for all `Δτ > 0`. -/
theorem opticallyThinFactor_error_bound {dtau : ℝ} (hdtau : 0 < dtau) :
    |(1 - Real.exp (-dtau)) / dtau - opticallyThinFactor dtau| ≤ dtau ^ 3 / 24 := by
  let g1 : ℝ → ℝ := fun x => Real.exp (-x) - (1 - x)
  have hg1 : ∀ x, 0 ≤ x → 0 ≤ g1 x := by
    intro x hx
    refine nonneg_of_hasDerivAt_nonneg (f := g1) (f' := fun y => 1 - Real.exp (-y))
      ?_ (by simp [g1]) ?_ hx
    · intro y
      have hexp : HasDerivAt (fun z : ℝ => Real.exp (-z)) (-Real.exp (-y)) y := by
        simpa using (hasDerivAt_id y).neg.exp
      have hlin : HasDerivAt (fun z : ℝ => 1 - z) (-1) y := by
        convert (hasDerivAt_const y 1).sub (hasDerivAt_id y) using 1
        · ext z
          dsimp
        · ring
      convert hexp.sub hlin using 1
      ring
    · intro y hy
      have hexp : Real.exp (-y) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      linarith
  let g2 : ℝ → ℝ := fun x => (1 - x + x ^ 2 / 2) - Real.exp (-x)
  have hg2 : ∀ x, 0 ≤ x → 0 ≤ g2 x := by
    intro x hx
    refine nonneg_of_hasDerivAt_nonneg (f := g2) (f' := g1)
      ?_ (by simp [g2]) hg1 hx
    · intro y
      have hp : HasDerivAt (fun z : ℝ => 1 - z + z ^ 2 / 2) (-1 + y) y := by
        convert ((hasDerivAt_const y 1).sub (hasDerivAt_id y)).add
          ((hasDerivAt_pow 2 y).div_const 2) using 1
        · ext z
          dsimp
        · ring
      have hexp : HasDerivAt (fun z : ℝ => Real.exp (-z)) (-Real.exp (-y)) y := by
        simpa using (hasDerivAt_id y).neg.exp
      convert hp.sub hexp using 1
      dsimp [g1]
      ring
  let g3 : ℝ → ℝ := fun x => Real.exp (-x) - (1 - x + x ^ 2 / 2 - x ^ 3 / 6)
  have hg3 : ∀ x, 0 ≤ x → 0 ≤ g3 x := by
    intro x hx
    refine nonneg_of_hasDerivAt_nonneg (f := g3) (f' := g2)
      ?_ (by simp [g3]) hg2 hx
    · intro y
      have hp : HasDerivAt (fun z : ℝ => 1 - z + z ^ 2 / 2 - z ^ 3 / 6)
          (-1 + y - y ^ 2 / 2) y := by
        convert (((hasDerivAt_const y 1).sub (hasDerivAt_id y)).add
          ((hasDerivAt_pow 2 y).div_const 2)).sub
          ((hasDerivAt_pow 3 y).div_const 6) using 1
        · ext z
          dsimp
        · ring
      have hexp : HasDerivAt (fun z : ℝ => Real.exp (-z)) (-Real.exp (-y)) y := by
        simpa using (hasDerivAt_id y).neg.exp
      convert hexp.sub hp using 1
      dsimp [g2]
      ring
  let g4 : ℝ → ℝ := fun x => (1 - x + x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 24) - Real.exp (-x)
  have hg4 : ∀ x, 0 ≤ x → 0 ≤ g4 x := by
    intro x hx
    refine nonneg_of_hasDerivAt_nonneg (f := g4) (f' := g3)
      ?_ (by simp [g4]) hg3 hx
    · intro y
      have hp : HasDerivAt (fun z : ℝ => 1 - z + z ^ 2 / 2 - z ^ 3 / 6 + z ^ 4 / 24)
          (-1 + y - y ^ 2 / 2 + y ^ 3 / 6) y := by
        convert ((((hasDerivAt_const y 1).sub (hasDerivAt_id y)).add
          ((hasDerivAt_pow 2 y).div_const 2)).sub
          ((hasDerivAt_pow 3 y).div_const 6)).add
          ((hasDerivAt_pow 4 y).div_const 24) using 1
        · ext z
          dsimp
        · ring
      have hexp : HasDerivAt (fun z : ℝ => Real.exp (-z)) (-Real.exp (-y)) y := by
        simpa using (hasDerivAt_id y).neg.exp
      convert hp.sub hexp using 1
      dsimp [g3]
      ring
  have hupper : (1 - dtau + dtau ^ 2 / 2 - dtau ^ 3 / 6) - Real.exp (-dtau) ≤ dtau ^ 4 / 24 := by
    have h3 : 0 ≤ g3 dtau := hg3 dtau hdtau.le
    dsimp [g3] at h3
    have hpow : 0 ≤ dtau ^ 4 / 24 := by positivity
    linarith
  have hlower : -(dtau ^ 4 / 24) ≤ (1 - dtau + dtau ^ 2 / 2 - dtau ^ 3 / 6) - Real.exp (-dtau) := by
    have h4 : 0 ≤ g4 dtau := hg4 dtau hdtau.le
    dsimp [g4] at h4
    linarith
  have habs :
      |(1 - dtau + dtau ^ 2 / 2 - dtau ^ 3 / 6) - Real.exp (-dtau)| ≤ dtau ^ 4 / 24 :=
    abs_le.mpr ⟨hlower, hupper⟩
  have hrewrite :
      (1 - Real.exp (-dtau)) / dtau - opticallyThinFactor dtau =
        ((1 - dtau + dtau ^ 2 / 2 - dtau ^ 3 / 6) - Real.exp (-dtau)) / dtau := by
    rw [opticallyThinFactor_apply]
    field_simp [hdtau.ne']
    ring
  rw [hrewrite, abs_div, abs_of_pos hdtau]
  have hdiv :
      |(1 - dtau + dtau ^ 2 / 2 - dtau ^ 3 / 6) - Real.exp (-dtau)| / dtau ≤
        (dtau ^ 4 / 24) / dtau :=
    div_le_div_of_nonneg_right habs hdtau.le
  have hpow : (dtau ^ 4 / 24) / dtau = dtau ^ 3 / 24 := by
    field_simp [hdtau.ne']
  rwa [hpow] at hdiv

/-! ### 4. Hemispherical Radiative Heat Flux Quadrature, Counterexample and Exact Repair -/

/-- Exact continuous hemispherical radiative heat flux
`S(O) = ∫_0^{2π} ∫_0^{π/2} S^{φ, θ}(O) sin φ cos φ dφ dθ`. -/
noncomputable def continuousHemisphericalFlux (sDir : ℝ → ℝ → ℝ) : ℝ :=
  ∫ theta in (0 : ℝ)..(2 * Real.pi),
    ∫ phi in (0 : ℝ)..(Real.pi / 2), sDir phi theta * Real.sin phi * Real.cos phi

/-- Definitional unfolding of `continuousHemisphericalFlux`. -/
lemma continuousHemisphericalFlux_def (sDir : ℝ → ℝ → ℝ) :
    continuousHemisphericalFlux sDir =
      ∫ theta in (0 : ℝ)..(2 * Real.pi),
        ∫ phi in (0 : ℝ)..(Real.pi / 2), sDir phi theta * Real.sin phi * Real.cos phi :=
  rfl

/-- Simplification rule for `continuousHemisphericalFlux`. -/
@[simp, grind =]
lemma continuousHemisphericalFlux_apply (sDir : ℝ → ℝ → ℝ) :
    continuousHemisphericalFlux sDir =
      ∫ theta in (0 : ℝ)..(2 * Real.pi),
        ∫ phi in (0 : ℝ)..(Real.pi / 2), sDir phi theta * Real.sin phi * Real.cos phi :=
  rfl

/-- For isotropic constant directional intensity `I₀`, the exact continuous hemispherical radiative
heat flux equals `π I₀`. -/
theorem continuousHemisphericalFlux_const (I₀ : ℝ) :
    continuousHemisphericalFlux (fun _ _ => I₀) = Real.pi * I₀ := by
  rw [continuousHemisphericalFlux_apply]
  have hinner :
      (∫ phi in (0 : ℝ)..(Real.pi / 2), I₀ * Real.sin phi * Real.cos phi) = I₀ / 2 := by
    have hderiv : ∀ phi ∈ Set.uIcc (0 : ℝ) (Real.pi / 2),
        HasDerivAt (fun x => I₀ * (Real.sin x ^ 2 / 2))
          (I₀ * Real.sin phi * Real.cos phi) phi := by
      intro phi _
      have hsin := ((Real.hasDerivAt_sin phi).pow 2).div_const 2 |>.const_mul I₀
      convert hsin using 1
      ring
    have hcont : Continuous (fun phi => I₀ * Real.sin phi * Real.cos phi) := by
      fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (hcont.intervalIntegrable 0 (Real.pi / 2))]
    simp
    ring
  simp_rw [hinner]
  rw [intervalIntegral.integral_const, smul_eq_mul]
  ring

/-- Paper discrete hemispherical radiative heat flux quadrature using `(cos φ_{p+1} - cos φ_p)`. -/
noncomputable def paperDiscreteHemisphericalFlux {nPhi nTheta : ℕ}
    (G : AngularGrid nPhi nTheta) : ℝ :=
  ∑ t : Fin nTheta, ∑ p : Fin nPhi,
    (1 / 4 : ℝ) *
      (G.flux p.castSucc t.castSucc + G.flux p.succ t.castSucc +
        G.flux p.castSucc t.succ + G.flux p.succ t.succ) *
      (Real.cos (G.phi p.succ) - Real.cos (G.phi p.castSucc)) *
      (G.theta t.succ - G.theta t.castSucc)

/-- Definitional unfolding of `paperDiscreteHemisphericalFlux`. -/
lemma paperDiscreteHemisphericalFlux_def {nPhi nTheta : ℕ} (G : AngularGrid nPhi nTheta) :
    paperDiscreteHemisphericalFlux G =
      ∑ t : Fin nTheta, ∑ p : Fin nPhi,
        (1 / 4 : ℝ) *
          (G.flux p.castSucc t.castSucc + G.flux p.succ t.castSucc +
            G.flux p.castSucc t.succ + G.flux p.succ t.succ) *
          (Real.cos (G.phi p.succ) - Real.cos (G.phi p.castSucc)) *
          (G.theta t.succ - G.theta t.castSucc) :=
  rfl

/-- Simplification rule for `paperDiscreteHemisphericalFlux`. -/
@[simp, grind =]
lemma paperDiscreteHemisphericalFlux_apply {nPhi nTheta : ℕ} (G : AngularGrid nPhi nTheta) :
    paperDiscreteHemisphericalFlux G =
      ∑ t : Fin nTheta, ∑ p : Fin nPhi,
        (1 / 4 : ℝ) *
          (G.flux p.castSucc t.castSucc + G.flux p.succ t.castSucc +
            G.flux p.castSucc t.succ + G.flux p.succ t.succ) *
          (Real.cos (G.phi p.succ) - Real.cos (G.phi p.castSucc)) *
          (G.theta t.succ - G.theta t.castSucc) :=
  rfl

/-- Repaired discrete hemispherical radiative heat flux quadrature replacing
`(cos φ_{p+1} - cos φ_p)` with the exact integral `(1 / 2) (sin^2 φ_{p+1} - sin^2 φ_p)` of
`sin φ cos φ` over `[φ_p, φ_{p+1}]`. -/
noncomputable def repairedDiscreteHemisphericalFlux {nPhi nTheta : ℕ}
    (G : AngularGrid nPhi nTheta) : ℝ :=
  ∑ t : Fin nTheta, ∑ p : Fin nPhi,
    (1 / 4 : ℝ) *
      (G.flux p.castSucc t.castSucc + G.flux p.succ t.castSucc +
        G.flux p.castSucc t.succ + G.flux p.succ t.succ) *
      ((1 / 2 : ℝ) * (Real.sin (G.phi p.succ) ^ 2 - Real.sin (G.phi p.castSucc) ^ 2)) *
      (G.theta t.succ - G.theta t.castSucc)

/-- Definitional unfolding of `repairedDiscreteHemisphericalFlux`. -/
lemma repairedDiscreteHemisphericalFlux_def {nPhi nTheta : ℕ} (G : AngularGrid nPhi nTheta) :
    repairedDiscreteHemisphericalFlux G =
      ∑ t : Fin nTheta, ∑ p : Fin nPhi,
        (1 / 4 : ℝ) *
          (G.flux p.castSucc t.castSucc + G.flux p.succ t.castSucc +
            G.flux p.castSucc t.succ + G.flux p.succ t.succ) *
          ((1 / 2 : ℝ) * (Real.sin (G.phi p.succ) ^ 2 - Real.sin (G.phi p.castSucc) ^ 2)) *
          (G.theta t.succ - G.theta t.castSucc) :=
  rfl

/-- Simplification rule for `repairedDiscreteHemisphericalFlux`. -/
@[simp, grind =]
lemma repairedDiscreteHemisphericalFlux_apply {nPhi nTheta : ℕ} (G : AngularGrid nPhi nTheta) :
    repairedDiscreteHemisphericalFlux G =
      ∑ t : Fin nTheta, ∑ p : Fin nPhi,
        (1 / 4 : ℝ) *
          (G.flux p.castSucc t.castSucc + G.flux p.succ t.castSucc +
            G.flux p.castSucc t.succ + G.flux p.succ t.succ) *
          ((1 / 2 : ℝ) * (Real.sin (G.phi p.succ) ^ 2 - Real.sin (G.phi p.castSucc) ^ 2)) *
          (G.theta t.succ - G.theta t.castSucc) :=
  rfl

private lemma sum_fin_sub (n : ℕ) (f : Fin (n + 1) → ℝ) :
    (∑ i : Fin n, (f i.succ - f i.castSucc)) = f ⟨n, Nat.lt_succ_self n⟩ - f 0 := by
  induction n with
  | zero =>
      simp
  | succ k ih =>
      rw [Fin.sum_univ_castSucc]
      have hcomm :
          (∑ i : Fin k, (f i.castSucc.succ - f i.castSucc.castSucc)) =
            ∑ i : Fin k, ((f ∘ Fin.castSucc) i.succ - (f ∘ Fin.castSucc) i.castSucc) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Fin.succ_castSucc]
        rfl
      rw [hcomm, ih (f ∘ Fin.castSucc)]
      simp only [Function.comp_apply, Fin.castSucc_mk, Fin.castSucc_zero]
      have hlast1 : (Fin.last k).succ = ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ := rfl
      have hlast2 : (Fin.last k).castSucc = ⟨k, Nat.lt_succ_of_lt (Nat.lt_succ_self k)⟩ := rfl
      rw [hlast1, hlast2]
      ring

/-- On every valid hemispherical partition `G` with constant directional intensity `I₀`,
`paperDiscreteHemisphericalFlux G` evaluates to `-2π I₀`. -/
theorem paperDiscreteHemisphericalFlux_const
    {nPhi nTheta : ℕ} {G : AngularGrid nPhi nTheta}
    (hG : IsHemisphericalPartition G) (I₀ : ℝ)
    (hflux : ∀ p t, G.flux p t = I₀) :
    paperDiscreteHemisphericalFlux G = -2 * Real.pi * I₀ := by
  rw [isHemisphericalPartition_iff] at hG
  rcases hG with ⟨_, _, hphi0, hphiN, _, htheta0, hthetaN, _⟩
  rw [paperDiscreteHemisphericalFlux_apply]
  have hinner : ∀ t : Fin nTheta,
      (∑ p : Fin nPhi,
        (1 / 4 : ℝ) *
          (G.flux p.castSucc t.castSucc + G.flux p.succ t.castSucc +
            G.flux p.castSucc t.succ + G.flux p.succ t.succ) *
          (Real.cos (G.phi p.succ) - Real.cos (G.phi p.castSucc)) *
          (G.theta t.succ - G.theta t.castSucc)) =
        (I₀ * ∑ p : Fin nPhi, (Real.cos (G.phi p.succ) - Real.cos (G.phi p.castSucc))) *
          (G.theta t.succ - G.theta t.castSucc) := by
    intro t
    have h1 :
        (∑ p : Fin nPhi,
          (1 / 4 : ℝ) *
            (G.flux p.castSucc t.castSucc + G.flux p.succ t.castSucc +
              G.flux p.castSucc t.succ + G.flux p.succ t.succ) *
            (Real.cos (G.phi p.succ) - Real.cos (G.phi p.castSucc)) *
            (G.theta t.succ - G.theta t.castSucc)) =
          ∑ p : Fin nPhi,
            (I₀ * (Real.cos (G.phi p.succ) - Real.cos (G.phi p.castSucc))) *
              (G.theta t.succ - G.theta t.castSucc) := by
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [hflux, hflux, hflux, hflux]
      ring
    rw [h1, ← Finset.sum_mul, ← Finset.mul_sum]
  have hterm :
      (∑ t : Fin nTheta, ∑ p : Fin nPhi,
        (1 / 4 : ℝ) *
          (G.flux p.castSucc t.castSucc + G.flux p.succ t.castSucc +
            G.flux p.castSucc t.succ + G.flux p.succ t.succ) *
          (Real.cos (G.phi p.succ) - Real.cos (G.phi p.castSucc)) *
          (G.theta t.succ - G.theta t.castSucc)) =
        I₀ * (∑ p : Fin nPhi, (Real.cos (G.phi p.succ) - Real.cos (G.phi p.castSucc))) *
          (∑ t : Fin nTheta, (G.theta t.succ - G.theta t.castSucc)) := by
    simp_rw [hinner, ← Finset.mul_sum]
  rw [hterm, sum_fin_sub nPhi (fun p => Real.cos (G.phi p)),
    sum_fin_sub nTheta G.theta, hphi0, hphiN, htheta0, hthetaN]
  simp
  ring

/-- Counterexample showing that for any positive grid counts `nPhi, nTheta > 0` and positive
isotropic intensity `I₀ > 0`, `uniformHemisphericalGrid nPhi nTheta I₀` is a valid hemispherical
partition with strictly positive continuous heat flux `π I₀ > 0`, whereas
`paperDiscreteHemisphericalFlux` produces a strictly negative value `-2π I₀ < 0`. -/
theorem paperDiscreteHemisphericalFlux_counterexample
    {nPhi nTheta : ℕ} (hnPhi : 0 < nPhi) (hnTheta : 0 < nTheta)
    {I₀ : ℝ} (hI : 0 < I₀) :
    let G := uniformHemisphericalGrid nPhi nTheta I₀
    IsHemisphericalPartition G ∧
      0 < continuousHemisphericalFlux (fun _ _ => I₀) ∧
      paperDiscreteHemisphericalFlux G < 0 := by
  intro G
  have hpart : IsHemisphericalPartition G :=
    isHemisphericalPartition_uniform hnPhi hnTheta I₀
  refine ⟨hpart, ?_, ?_⟩
  · rw [continuousHemisphericalFlux_const]
    exact mul_pos Real.pi_pos hI
  · rw [paperDiscreteHemisphericalFlux_const hpart I₀ (fun _ _ => rfl)]
    nlinarith [Real.pi_pos]

/-- Concrete `4 × 4` unit-intensity counterexample for `paperDiscreteHemisphericalFlux`. -/
theorem paperDiscreteHemisphericalFlux_counterexample_4x4 :
    let G := uniformHemisphericalGrid 4 4 1
    IsHemisphericalPartition G ∧
      continuousHemisphericalFlux (fun _ _ => 1) = Real.pi ∧
      paperDiscreteHemisphericalFlux G = -2 * Real.pi ∧
      paperDiscreteHemisphericalFlux G < 0 := by
  intro G
  have hpart : IsHemisphericalPartition G :=
    isHemisphericalPartition_uniform (by norm_num) (by norm_num) 1
  refine ⟨hpart, ?_, ?_, ?_⟩
  · rw [continuousHemisphericalFlux_const, mul_one]
  · rw [paperDiscreteHemisphericalFlux_const hpart 1 (fun _ _ => rfl), mul_one]
  · rw [paperDiscreteHemisphericalFlux_const hpart 1 (fun _ _ => rfl), mul_one]
    nlinarith [Real.pi_pos]

/-- Nonnegativity of every solid-angle quadrature weight in `repairedDiscreteHemisphericalFlux`
on any valid hemispherical partition `G`. -/
theorem repairedDiscreteHemisphericalFlux_weight_nonneg
    {nPhi nTheta : ℕ} {G : AngularGrid nPhi nTheta}
    (hG : IsHemisphericalPartition G) (p : Fin nPhi) (t : Fin nTheta) :
    0 ≤ (1 / 2 : ℝ) * (Real.sin (G.phi p.succ) ^ 2 - Real.sin (G.phi p.castSucc) ^ 2) *
      (G.theta t.succ - G.theta t.castSucc) := by
  rw [isHemisphericalPartition_iff] at hG
  rcases hG with ⟨_, _, hphi0, hphiN, hphi_mono, _, _, htheta_mono⟩
  have htheta_diff : 0 ≤ G.theta t.succ - G.theta t.castSucc :=
    sub_nonneg.mpr (htheta_mono (Fin.castSucc_lt_succ : t.castSucc < t.succ)).le
  have hphi_lt : G.phi p.castSucc < G.phi p.succ :=
    hphi_mono (Fin.castSucc_lt_succ : p.castSucc < p.succ)
  have hphi_ge0 : 0 ≤ G.phi p.castSucc := by
    rw [← hphi0]
    exact hphi_mono.monotone (Fin.zero_le p.castSucc)
  have hphi_le_pi2 : G.phi p.succ ≤ Real.pi / 2 := by
    rw [← hphiN]
    exact hphi_mono.monotone (Nat.succ_le_of_lt p.isLt)
  have hmem1 : G.phi p.castSucc ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [Real.pi_pos], hphi_lt.le.trans hphi_le_pi2⟩
  have hmem2 : G.phi p.succ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [Real.pi_pos], hphi_le_pi2⟩
  have hsin_nonneg : 0 ≤ Real.sin (G.phi p.castSucc) :=
    Real.sin_nonneg_of_nonneg_of_le_pi hphi_ge0
      (hphi_lt.le.trans (hphi_le_pi2.trans (by linarith [Real.pi_pos])))
  have hsin_lt : Real.sin (G.phi p.castSucc) < Real.sin (G.phi p.succ) :=
    Real.strictMonoOn_sin hmem1 hmem2 hphi_lt
  have hsin_sq : Real.sin (G.phi p.castSucc) ^ 2 ≤ Real.sin (G.phi p.succ) ^ 2 := by
    nlinarith
  have hsin_diff : 0 ≤ Real.sin (G.phi p.succ) ^ 2 - Real.sin (G.phi p.castSucc) ^ 2 :=
    sub_nonneg.mpr hsin_sq
  positivity

/-- Nonnegativity of `repairedDiscreteHemisphericalFlux` on any valid hemispherical partition with
nonnegative directional fluxes. -/
theorem repairedDiscreteHemisphericalFlux_nonneg
    {nPhi nTheta : ℕ} {G : AngularGrid nPhi nTheta}
    (hG : IsHemisphericalPartition G) (hflux : ∀ p t, 0 ≤ G.flux p t) :
    0 ≤ repairedDiscreteHemisphericalFlux G := by
  rw [repairedDiscreteHemisphericalFlux_apply]
  refine Finset.sum_nonneg fun t _ => Finset.sum_nonneg fun p _ => ?_
  have hw := repairedDiscreteHemisphericalFlux_weight_nonneg hG p t
  have hf1 := hflux p.castSucc t.castSucc
  have hf2 := hflux p.succ t.castSucc
  have hf3 := hflux p.castSucc t.succ
  have hf4 := hflux p.succ t.succ
  have havg : 0 ≤ (1 / 4 : ℝ) *
      (G.flux p.castSucc t.castSucc + G.flux p.succ t.castSucc +
        G.flux p.castSucc t.succ + G.flux p.succ t.succ) := by
    positivity
  have hassoc :
      (1 / 4 : ℝ) *
        (G.flux p.castSucc t.castSucc + G.flux p.succ t.castSucc +
          G.flux p.castSucc t.succ + G.flux p.succ t.succ) *
        ((1 / 2 : ℝ) * (Real.sin (G.phi p.succ) ^ 2 - Real.sin (G.phi p.castSucc) ^ 2)) *
        (G.theta t.succ - G.theta t.castSucc) =
        ((1 / 4 : ℝ) *
          (G.flux p.castSucc t.castSucc + G.flux p.succ t.castSucc +
            G.flux p.castSucc t.succ + G.flux p.succ t.succ)) *
          ((1 / 2 : ℝ) * (Real.sin (G.phi p.succ) ^ 2 - Real.sin (G.phi p.castSucc) ^ 2) *
            (G.theta t.succ - G.theta t.castSucc)) := by
    ring
  rw [hassoc]
  exact mul_nonneg havg hw

/-- Exact constant-flux agreement: on every valid hemispherical partition `G` with constant
directional intensity `I₀`, `repairedDiscreteHemisphericalFlux G` equals `π I₀`. -/
theorem repairedDiscreteHemisphericalFlux_const
    {nPhi nTheta : ℕ} {G : AngularGrid nPhi nTheta}
    (hG : IsHemisphericalPartition G) (I₀ : ℝ)
    (hflux : ∀ p t, G.flux p t = I₀) :
    repairedDiscreteHemisphericalFlux G = Real.pi * I₀ := by
  rw [isHemisphericalPartition_iff] at hG
  rcases hG with ⟨_, _, hphi0, hphiN, _, htheta0, hthetaN, _⟩
  rw [repairedDiscreteHemisphericalFlux_apply]
  have hinner : ∀ t : Fin nTheta,
      (∑ p : Fin nPhi,
        (1 / 4 : ℝ) *
          (G.flux p.castSucc t.castSucc + G.flux p.succ t.castSucc +
            G.flux p.castSucc t.succ + G.flux p.succ t.succ) *
          ((1 / 2 : ℝ) * (Real.sin (G.phi p.succ) ^ 2 - Real.sin (G.phi p.castSucc) ^ 2)) *
          (G.theta t.succ - G.theta t.castSucc)) =
        ((I₀ / 2) *
          ∑ p : Fin nPhi, (Real.sin (G.phi p.succ) ^ 2 - Real.sin (G.phi p.castSucc) ^ 2)) *
          (G.theta t.succ - G.theta t.castSucc) := by
    intro t
    have h1 :
        (∑ p : Fin nPhi,
          (1 / 4 : ℝ) *
            (G.flux p.castSucc t.castSucc + G.flux p.succ t.castSucc +
              G.flux p.castSucc t.succ + G.flux p.succ t.succ) *
            ((1 / 2 : ℝ) * (Real.sin (G.phi p.succ) ^ 2 - Real.sin (G.phi p.castSucc) ^ 2)) *
            (G.theta t.succ - G.theta t.castSucc)) =
          ∑ p : Fin nPhi,
            ((I₀ / 2) * (Real.sin (G.phi p.succ) ^ 2 - Real.sin (G.phi p.castSucc) ^ 2)) *
              (G.theta t.succ - G.theta t.castSucc) := by
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [hflux, hflux, hflux, hflux]
      ring
    rw [h1, ← Finset.sum_mul, ← Finset.mul_sum]
  have hterm :
      (∑ t : Fin nTheta, ∑ p : Fin nPhi,
        (1 / 4 : ℝ) *
          (G.flux p.castSucc t.castSucc + G.flux p.succ t.castSucc +
            G.flux p.castSucc t.succ + G.flux p.succ t.succ) *
          ((1 / 2 : ℝ) * (Real.sin (G.phi p.succ) ^ 2 - Real.sin (G.phi p.castSucc) ^ 2)) *
          (G.theta t.succ - G.theta t.castSucc)) =
        (I₀ / 2) *
          (∑ p : Fin nPhi, (Real.sin (G.phi p.succ) ^ 2 - Real.sin (G.phi p.castSucc) ^ 2)) *
          (∑ t : Fin nTheta, (G.theta t.succ - G.theta t.castSucc)) := by
    simp_rw [hinner, ← Finset.mul_sum]
  rw [hterm, sum_fin_sub nPhi (fun p => Real.sin (G.phi p) ^ 2),
    sum_fin_sub nTheta G.theta, hphi0, hphiN, htheta0, hthetaN]
  simp
  ring

/-- Exact equality between `repairedDiscreteHemisphericalFlux G` and
`continuousHemisphericalFlux (fun _ _ => I₀)` on every valid hemispherical partition `G`. -/
theorem repairedDiscreteHemisphericalFlux_const_eq_continuous
    {nPhi nTheta : ℕ} {G : AngularGrid nPhi nTheta}
    (hG : IsHemisphericalPartition G) (I₀ : ℝ)
    (hflux : ∀ p t, G.flux p t = I₀) :
    repairedDiscreteHemisphericalFlux G = continuousHemisphericalFlux (fun _ _ => I₀) := by
  rw [repairedDiscreteHemisphericalFlux_const hG I₀ hflux, continuousHemisphericalFlux_const]

end Papers.arxiv_2604_11856
