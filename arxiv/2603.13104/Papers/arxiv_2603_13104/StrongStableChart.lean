module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ester Beatriz, Everaldo M. Bonotto,
   Phillipo Lappicy, "The Bianchi IX attractor in modified gravity", arXiv:2603.13104,
   https://arxiv.org/abs/2603.13104, DOI: https://doi.org/10.1063/5.0333743. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2603_13104/README.md.
-/

public import Papers.arxiv_2603_13104.BianchiVI0

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.Normed.Operator.Exponential
import TauCeti.Analysis.ODE.ExponentialDichotomy.Hyperbolic

/-!
# Constraint Chart and Exponential Dichotomy at `p_{VI₀}` in the Supercritical Regime

5D linearization at `p_{VI₀}`, strong-stable eigenvector `e_{ss}`, smooth 4D constraint chart
`(chartTo5, proj5To4)` and reduced vector field `bianchi4VF`, rank-1 spectral projection
`strongStableProj4`, and hyperbolic exponential dichotomy for `v > 1 / 2` under standard Lean
axioms (`main.tex`). The local 1D strong-stable manifold
`W^{ss}(p_{VI₀})` and `(2.20a–d)` expansions reside in
`Papers.arxiv_2603_13104.StrongStableManifold`.

## Main declarations

* **Equilibrium linearization & eigenvector**: `rVI0`, `strongStableEigenvector5`,
  `bianchi5DF`, `constraint5DF`, `hasFDerivAt_bianchi5VF_pVI05`,
  `hasFDerivAt_constraint5_pVI05`, `bianchi5DF_strongStableEigenvector5`,
  `constraint5DF_strongStableEigenvector5`.
* **Constraint chart & reduced 4D ODE**: `rad4`, `chartTo5`, `proj5To4`, `bianchi4VF`,
  `contDiffOn_chartTo5`, `contDiffOn_bianchi4VF`, `isSolution5On_comp_chartTo5`,
  `isIntegralCurveOn_proj5To4_of_isSolution5On`.
* **Hyperbolic dichotomy**: `strongStableEigenvector4`, `bianchi4DF`, `strongStableProj4`,
  `hasFDerivAt_bianchi4VF_zero`, `bianchi4DF_strongStableEigenvector4`,
  `exists_dichotomy_bianchi4DF`.

## Source correspondence

* `main.tex`: `\label{lem:strong-stable-pVI}`, `\label{1dSSEV}`.

## Formalization Notes

None.
-/

public section

open Filter Metric Set Topology
open scoped NNReal Polynomial

namespace Papers.arxiv_2603_13104

/-! ### 1. Equilibrium `p_{VI₀}`, Strong-Stable Eigenvector, and 5D Linearization -/

section Linearization5D

/-- Auxiliary radical `r₀(v) = √(4 v² - 1)` appearing in `p_{VI₀}` and its strong-stable
eigenvector for `v > 1 / 2`. -/
noncomputable def rVI0 (v : ℝ) : ℝ := Real.sqrt (4 * v ^ 2 - 1)

theorem rVI0_def (v : ℝ) : rVI0 v = Real.sqrt (4 * v ^ 2 - 1) := by rfl

theorem rVI0_pos {v : ℝ} (hv : 1 / 2 < v) : 0 < rVI0 v :=
  Real.sqrt_pos.mpr (by nlinarith)

theorem rVI0_ne_zero {v : ℝ} (hv : 1 / 2 < v) : rVI0 v ≠ 0 :=
  (rVI0_pos hv).ne'

theorem rVI0_sq {v : ℝ} (hv : 1 / 2 < v) : rVI0 v ^ 2 = 4 * v ^ 2 - 1 :=
  Real.sq_sqrt (by nlinarith)

/-- Strong-stable eigenvector `e_{ss}` of `p_{VI₀}` normalized with `Σ₋ = 1`. -/
noncomputable def strongStableEigenvector5 (v : ℝ) : EuclideanSpace ℝ (Fin 5) :=
  WithLp.toLp 2 ![
    0, 1, (8 * v ^ 2 + 1) / (Real.sqrt 3 * rVI0 v),
    Real.sqrt 3 * rVI0 v / 6, Real.sqrt 3 * rVI0 v / 6
  ]

theorem strongStableEigenvector5_def (v : ℝ) :
    strongStableEigenvector5 v = WithLp.toLp 2 ![
      0, 1, (8 * v ^ 2 + 1) / (Real.sqrt 3 * rVI0 v),
      Real.sqrt 3 * rVI0 v / 6, Real.sqrt 3 * rVI0 v / 6
    ] := by rfl

@[simp, grind =] theorem strongStableEigenvector5_apply (v : ℝ) (i : Fin 5) :
    strongStableEigenvector5 v i = ![
      0, 1, (8 * v ^ 2 + 1) / (Real.sqrt 3 * rVI0 v),
      Real.sqrt 3 * rVI0 v / 6, Real.sqrt 3 * rVI0 v / 6
    ] i := by rfl

theorem strongStableEigenvector5_eq_sqrt_mul (v : ℝ) :
    strongStableEigenvector5 v = WithLp.toLp 2 ![
      0, 1, (8 * v ^ 2 + 1) / Real.sqrt (3 * (4 * v ^ 2 - 1)),
      Real.sqrt (3 * (4 * v ^ 2 - 1)) / 6, Real.sqrt (3 * (4 * v ^ 2 - 1)) / 6
    ] := by
  have hsq : Real.sqrt (3 * (4 * v ^ 2 - 1)) = Real.sqrt 3 * rVI0 v := by
    rw [Real.sqrt_mul (by norm_num), rVI0_def]
  rw [hsq]; rfl

private theorem hasFDerivAt_coord5 (p : EuclideanSpace ℝ (Fin 5)) (i : Fin 5) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 5) ↦ y i)
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 5 ↦ ℝ) i) p :=
  PiLp.hasFDerivAt_apply 2 p i

private theorem hasFDerivAt_sq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {f' : E →L[ℝ] ℝ} {p : E} (hf : HasFDerivAt f f' p) :
    HasFDerivAt (f ^ 2) ((2 * f p) • f') p := by
  exact ((hf.mul hf).congr_fderiv (by ext x; simp; ring)).congr_of_eventuallyEq
    (Eventually.of_forall fun y ↦ pow_two (f y))

/-- Exact Fréchet derivative of `bianchi5VF v` at `p_{VI₀}` for `v > 1 / 2`. -/
noncomputable def bianchi5DF (v : ℝ) :
    EuclideanSpace ℝ (Fin 5) →L[ℝ] EuclideanSpace ℝ (Fin 5) where
  toFun y := WithLp.toLp 2 ![
    ((4 * v ^ 2 - 3) / v) * y 0 + (2 * rVI0 v / v) * y 3 - (2 * rVI0 v / v) * y 4,
    ((4 * v ^ 2 - 1) / v) * y 1 - (Real.sqrt 3 * rVI0 v / v) * y 2 +
      (Real.sqrt 3 * rVI0 v / v) * y 3 + (Real.sqrt 3 * rVI0 v / v) * y 4,
    (-3 / v) * y 2,
    (rVI0 v / (2 * v)) * y 0 - (Real.sqrt 3 * rVI0 v / (2 * v)) * y 1,
    -(rVI0 v / (2 * v)) * y 0 - (Real.sqrt 3 * rVI0 v / (2 * v)) * y 1
  ]
  map_add' _ _ := by
    refine euclidean_fin5_ext ?_ ?_ ?_ ?_ ?_ <;>
      (simp only [PiLp.add_apply, Matrix.cons_val]; ring)
  map_smul' _ _ := by
    refine euclidean_fin5_ext ?_ ?_ ?_ ?_ ?_ <;>
      (simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Matrix.cons_val]; ring)
  cont := by
    have hc := fun i : Fin 5 ↦ PiLp.continuous_apply 2 (fun _ : Fin 5 ↦ ℝ) i
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
    fin_cases i <;> simp only [Fin.isValue] <;> continuity

@[simp, grind =] theorem bianchi5DF_apply (v : ℝ) (y : EuclideanSpace ℝ (Fin 5)) (i : Fin 5) :
    bianchi5DF v y i = ![
      ((4 * v ^ 2 - 3) / v) * y 0 + (2 * rVI0 v / v) * y 3 - (2 * rVI0 v / v) * y 4,
      ((4 * v ^ 2 - 1) / v) * y 1 - (Real.sqrt 3 * rVI0 v / v) * y 2 +
        (Real.sqrt 3 * rVI0 v / v) * y 3 + (Real.sqrt 3 * rVI0 v / v) * y 4,
      (-3 / v) * y 2,
      (rVI0 v / (2 * v)) * y 0 - (Real.sqrt 3 * rVI0 v / (2 * v)) * y 1,
      -(rVI0 v / (2 * v)) * y 0 - (Real.sqrt 3 * rVI0 v / (2 * v)) * y 1
    ] i := by rfl

/-- Exact Fréchet derivative of `constraint5` at `p_{VI₀}`. -/
noncomputable def constraint5DF (v : ℝ) : EuclideanSpace ℝ (Fin 5) →L[ℝ] ℝ where
  toFun y := (1 / v) * y 0 - (rVI0 v / v) * y 3 + (rVI0 v / v) * y 4
  map_add' _ _ := by simp only [PiLp.add_apply]; ring
  map_smul' _ _ := by simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; ring
  cont := let c := PiLp.continuous_apply 2 (fun _ : Fin 5 ↦ ℝ)
    ((continuous_const.mul (c 0)).sub (continuous_const.mul (c 3))).add
      (continuous_const.mul (c 4))

@[simp, grind =] theorem constraint5DF_apply (v : ℝ) (y : EuclideanSpace ℝ (Fin 5)) :
    constraint5DF v y = (1 / v) * y 0 - (rVI0 v / v) * y 3 + (rVI0 v / v) * y 4 := by rfl

/-- Fréchet differentiability of `bianchi5VF v` at `p_{VI₀}` for `v > 1 / 2`. -/
theorem hasFDerivAt_bianchi5VF_pVI05 {v : ℝ} (hv : 1 / 2 < v) :
    HasFDerivAt (bianchi5VF v) (bianchi5DF v) (pVI05 v) := by
  have hv0 : v ≠ 0 := by linarith
  have hrsq : rVI0 v ^ 2 = 4 * v ^ 2 - 1 := rVI0_sq hv
  rw [← hasFDerivWithinAt_univ, hasFDerivWithinAt_piLp]
  intro i; rw [hasFDerivWithinAt_univ]
  let p := pVI05 v
  let d := hasFDerivAt_coord5 p
  have hsig : HasFDerivAt sigmaSq5
      ((2 * p 0) • PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 5 ↦ ℝ) 0 +
        (2 * p 1) • PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 5 ↦ ℝ) 1) p :=
    ((hasFDerivAt_sq (d 0)).add (hasFDerivAt_sq (d 1))).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ by simp [sigmaSq5_def, Pi.pow_apply, Pi.add_apply])
  have hp : p 0 = -1 / (2 * v) ∧ p 1 = 0 ∧ p 2 = 0 ∧ p 3 = rVI0 v / (4 * v) ∧
      p 4 = -rVI0 v / (4 * v) := by simp [p, pVI05_apply, rVI0_def]
  have hs0 : sigmaSq5 p = 1 / (4 * v ^ 2) := by
    simp [sigmaSq5_def, hp.1, hp.2.1]; field_simp [hv0]; norm_num
  fin_cases i
  · have hf := ((((hasFDerivAt_const (1 : ℝ) p).sub hsig).const_mul (4 * v)).mul (d 0)).add
      (((hasFDerivAt_sq ((d 4).sub (d 3))).sub
        ((d 2).mul ((((d 2).const_mul 2).sub (d 3)).sub (d 4)))).const_mul 2)
    refine (hf.congr_fderiv ?_).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ by simp [bianchi5VF_apply, shearForcePlus5_def])
    ext w; simp [bianchi5DF_apply, hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1,
      hp.2.2.2.2, hs0]; field_simp [hv0]; ring
  · have hf := ((((hasFDerivAt_const (1 : ℝ) p).sub hsig).const_mul (4 * v)).mul (d 1)).add
      ((((d 4).sub (d 3)).const_mul (2 * Real.sqrt 3)).mul (((d 2).sub (d 3)).sub (d 4)))
    refine (hf.congr_fderiv ?_).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ by simp [bianchi5VF_apply, shearForceMinus5_def])
    ext w; simp [bianchi5DF_apply, hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1,
      hp.2.2.2.2, hs0]; field_simp [hv0]; ring
  · have hf := (((hsig.const_mul (2 * v)).sub ((d 0).const_mul 2)).const_mul (-2)).mul (d 2)
    refine (hf.congr_fderiv ?_).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ by simp [bianchi5VF_apply])
    ext w; simp [bianchi5DF_apply, Matrix.cons_val, hp.1, hp.2.1, hp.2.2.1, hs0]
    field_simp [hv0]; ring
  · have hf := ((((hsig.const_mul (2 * v)).add (d 0)).add
        ((d 1).const_mul (Real.sqrt 3))).const_mul (-2)).mul (d 3)
    refine (hf.congr_fderiv ?_).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ by simp [bianchi5VF_apply])
    ext w; simp [bianchi5DF_apply, Matrix.cons_val, hp.1, hp.2.1, hp.2.2.2.1, hs0]
    field_simp [hv0]; ring
  · have hf := ((((hsig.const_mul (2 * v)).add (d 0)).sub
        ((d 1).const_mul (Real.sqrt 3))).const_mul (-2)).mul (d 4)
    refine (hf.congr_fderiv ?_).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ by simp [bianchi5VF_apply])
    ext w; simp [bianchi5DF_apply, Matrix.cons_val, hp.1, hp.2.1, hp.2.2.2.2, hs0]
    field_simp [hv0]; ring

/-- Fréchet differentiability of `constraint5` at `p_{VI₀}` for `v > 1 / 2`. -/
theorem hasFDerivAt_constraint5_pVI05 {v : ℝ} (hv : 1 / 2 < v) :
    HasFDerivAt constraint5 (constraint5DF v) (pVI05 v) := by
  have hv0 : v ≠ 0 := by linarith
  let p := pVI05 v
  let d := hasFDerivAt_coord5 p
  have hsig := (hasFDerivAt_sq (d 0)).add (hasFDerivAt_sq (d 1))
  have homk := (((((hasFDerivAt_sq (d 2)).add (hasFDerivAt_sq (d 3))).add
      (hasFDerivAt_sq (d 4))).sub (((d 2).const_mul 2).mul (d 3))).sub
      (((d 3).const_mul 2).mul (d 4))).sub (((d 4).const_mul 2).mul (d 2))
  refine (((hasFDerivAt_const (1 : ℝ) p).sub hsig).sub homk |>.congr_fderiv
      ?_).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ by simp [constraint5_def, sigmaSq5_def, omegaK5_def])
  ext w
  simp [constraint5DF_apply, p, pVI05_apply, rVI0_def]; field_simp [hv0]; ring

/-- `e_{ss}` is an eigenvector of `bianchi5DF v` with eigenvalue `-3 / v`. -/
theorem bianchi5DF_strongStableEigenvector5 {v : ℝ} (hv : 1 / 2 < v) :
    bianchi5DF v (strongStableEigenvector5 v) = (-3 / v) • strongStableEigenvector5 v := by
  have hv0 : v ≠ 0 := by linarith
  have hr0 : rVI0 v ≠ 0 := rVI0_ne_zero hv
  have hs3 : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hrsq : rVI0 v ^ 2 = 4 * v ^ 2 - 1 := rVI0_sq hv
  refine euclidean_fin5_ext ?_ ?_ ?_ ?_ ?_
  · simp [bianchi5DF_apply, strongStableEigenvector5_apply]
  · simp only [Fin.isValue, bianchi5DF_apply, PiLp.smul_apply, smul_eq_mul,
      strongStableEigenvector5_apply, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val]
    field_simp [hv0, hr0, hs3]; ring_nf; rw [hsq3, hrsq]; ring
  · simp [bianchi5DF_apply, strongStableEigenvector5_apply]
  · simp [bianchi5DF_apply, strongStableEigenvector5_apply]; ring
  · simp [bianchi5DF_apply, strongStableEigenvector5_apply]; ring

/-- `e_{ss}` lies in the tangent space `ker (constraint5DF v)` to `{constraint5 = 0}`. -/
theorem constraint5DF_strongStableEigenvector5 (v : ℝ) :
    constraint5DF v (strongStableEigenvector5 v) = 0 := by
  simp [constraint5DF_apply, strongStableEigenvector5_apply, Matrix.cons_val]

end Linearization5D

/-! ### 2. Smooth 4D Constraint Chart and Reduced Vector Field -/

section ConstraintChart

/-- Radical `rad4 v z = (N₃ - (N₁ + N₂))²` inside the 4D constraint chart centered at `p_{VI₀}`. -/
noncomputable def rad4 (v : ℝ) (z : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  1 - (-1 / (2 * v) + z 0) ^ 2 - z 1 ^ 2 + 4 * z 2 * (rVI0 v / (4 * v) + z 3)

theorem rad4_def (v : ℝ) (z : EuclideanSpace ℝ (Fin 4)) :
    rad4 v z = 1 - (-1 / (2 * v) + z 0) ^ 2 - z 1 ^ 2 + 4 * z 2 * (rVI0 v / (4 * v) + z 3) := by
  rfl

theorem rad4_zero {v : ℝ} (hv : 1 / 2 < v) : rad4 v 0 = (rVI0 v / (2 * v)) ^ 2 := by
  have hv0 : v ≠ 0 := by linarith
  have hrsq : rVI0 v ^ 2 = 4 * v ^ 2 - 1 := rVI0_sq hv
  simp only [rad4_def, PiLp.zero_apply, add_zero, zero_pow (by norm_num : 2 ≠ 0),
    sub_zero, mul_zero]
  field_simp [hv0]; linarith

theorem rad4_zero_pos {v : ℝ} (hv : 1 / 2 < v) : 0 < rad4 v 0 := by
  rw [rad4_zero hv]; exact sq_pos_of_pos (div_pos (rVI0_pos hv) (by linarith))

theorem continuous_rad4 (v : ℝ) : Continuous (rad4 v) := by
  let c := PiLp.continuous_apply 2 (fun _ : Fin 4 ↦ ℝ)
  exact (((continuous_const.sub ((continuous_const.add (c 0)).pow 2)).sub ((c 1).pow 2)).add
    ((continuous_const.mul (c 2)).mul (continuous_const.add (c 3))))

theorem exists_closedBall_rad4_pos {v : ℝ} (hv : 1 / 2 < v) :
    ∃ δ > 0, ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 4)) δ, 0 < rad4 v z := by
  have hnhds : {z | 0 < rad4 v z} ∈ 𝓝 (0 : EuclideanSpace ℝ (Fin 4)) :=
    (isOpen_lt continuous_const (continuous_rad4 v)).mem_nhds (rad4_zero_pos hv)
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp hnhds
  exact ⟨r / 2, half_pos hr, fun z hz ↦ hsub (Metric.closedBall_subset_ball (half_lt_self hr) hz)⟩

/-- Smooth chart `EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 5)` solving `constraint5 = 0`
for `N₃` near `p_{VI₀}`. -/
noncomputable def chartTo5 (v : ℝ) (z : EuclideanSpace ℝ (Fin 4)) :
    EuclideanSpace ℝ (Fin 5) :=
  WithLp.toLp 2 ![
    -1 / (2 * v) + z 0, z 1, z 2, rVI0 v / (4 * v) + z 3,
    z 2 + rVI0 v / (4 * v) + z 3 - Real.sqrt (rad4 v z)
  ]

theorem chartTo5_def (v : ℝ) (z : EuclideanSpace ℝ (Fin 4)) :
    chartTo5 v z = WithLp.toLp 2 ![
      -1 / (2 * v) + z 0, z 1, z 2, rVI0 v / (4 * v) + z 3,
      z 2 + rVI0 v / (4 * v) + z 3 - Real.sqrt (rad4 v z)
    ] := by rfl

@[simp, grind =] theorem chartTo5_apply (v : ℝ) (z : EuclideanSpace ℝ (Fin 4)) (i : Fin 5) :
    chartTo5 v z i = ![
      -1 / (2 * v) + z 0, z 1, z 2, rVI0 v / (4 * v) + z 3,
      z 2 + rVI0 v / (4 * v) + z 3 - Real.sqrt (rad4 v z)
    ] i := by rfl

theorem chartTo5_zero {v : ℝ} (hv : 1 / 2 < v) : chartTo5 v 0 = pVI05 v := by
  have hsq : Real.sqrt (rad4 v 0) = rVI0 v / (2 * v) := by
    rw [rad4_zero hv, Real.sqrt_sq (div_pos (rVI0_pos hv) (by linarith)).le]
  refine euclidean_fin5_ext ?_ ?_ ?_ ?_ ?_ <;>
    simp only [Fin.isValue, chartTo5_apply, PiLp.zero_apply, add_zero, zero_add,
      Matrix.cons_val, pVI05_apply, rVI0_def]
  rw [← rVI0_def, hsq]; ring

theorem constraint5_chartTo5 {v : ℝ} {z : EuclideanSpace ℝ (Fin 4)} (hz : 0 ≤ rad4 v z) :
    constraint5 (chartTo5 v z) = 0 := by
  have hsq : Real.sqrt (rad4 v z) ^ 2 = rad4 v z := Real.sq_sqrt hz
  conv_rhs at hsq => rw [rad4_def]
  simp only [constraint5_def, sigmaSq5_def, omegaK5_def, chartTo5_apply, Matrix.cons_val]
  linear_combination -hsq

theorem chartTo5_coord4_sub_lt {v : ℝ} {z : EuclideanSpace ℝ (Fin 4)} (hz : 0 < rad4 v z) :
    chartTo5 v z 4 < chartTo5 v z 2 + chartTo5 v z 3 := by
  simp only [chartTo5_apply, Matrix.cons_val]; linarith [Real.sqrt_pos.mpr hz]

/-- Coordinate projection `EuclideanSpace ℝ (Fin 5) → EuclideanSpace ℝ (Fin 4)` centered at
`p_{VI₀}`. -/
noncomputable def proj5To4 (v : ℝ) (y : EuclideanSpace ℝ (Fin 5)) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 ![y 0 + 1 / (2 * v), y 1, y 2, y 3 - rVI0 v / (4 * v)]

theorem proj5To4_def (v : ℝ) (y : EuclideanSpace ℝ (Fin 5)) :
    proj5To4 v y = WithLp.toLp 2 ![y 0 + 1 / (2 * v), y 1, y 2, y 3 - rVI0 v / (4 * v)] := by rfl

@[simp, grind =] theorem proj5To4_apply (v : ℝ) (y : EuclideanSpace ℝ (Fin 5)) (i : Fin 4) :
    proj5To4 v y i = ![y 0 + 1 / (2 * v), y 1, y 2, y 3 - rVI0 v / (4 * v)] i := by rfl

theorem proj5To4_pVI05 (v : ℝ) : proj5To4 v (pVI05 v) = 0 := by
  refine PiLp.ext fun i ↦ ?_
  fin_cases i <;> simp [proj5To4_apply, pVI05_apply, Matrix.cons_val, rVI0_def]; ring

@[simp, grind =] theorem proj5To4_chartTo5 (v : ℝ) (z : EuclideanSpace ℝ (Fin 4)) :
    proj5To4 v (chartTo5 v z) = z := by
  refine PiLp.ext fun i ↦ ?_
  fin_cases i <;> simp [proj5To4_apply, chartTo5_apply, Matrix.cons_val]; ring

theorem chartTo5_proj5To4 {v : ℝ} {y : EuclideanSpace ℝ (Fin 5)}
    (hcon : constraint5 y = 0) (hlt : y 4 < y 2 + y 3) :
    chartTo5 v (proj5To4 v y) = y := by
  have hrad : rad4 v (proj5To4 v y) = (y 2 + y 3 - y 4) ^ 2 := by
    simp only [rad4_def, proj5To4_apply, Matrix.cons_val]
    rw [constraint5_def, sigmaSq5_def, omegaK5_def] at hcon; linear_combination hcon
  have hsq : Real.sqrt (rad4 v (proj5To4 v y)) = y 2 + y 3 - y 4 := by
    rw [hrad, Real.sqrt_sq (by linarith)]
  refine euclidean_fin5_ext ?_ ?_ ?_ ?_ ?_ <;>
    simp [chartTo5_apply, proj5To4_apply, Matrix.cons_val, hsq]; ring

theorem norm_proj5To4_le (v : ℝ) (y : EuclideanSpace ℝ (Fin 5)) :
    ‖proj5To4 v y‖ ≤ ‖y - pVI05 v‖ := by
  have hsq : ‖proj5To4 v y‖ ^ 2 ≤ ‖y - pVI05 v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_five]
    simp only [Real.norm_eq_abs, sq_abs, proj5To4_apply, PiLp.sub_apply, pVI05_apply,
      Matrix.cons_val, rVI0_def, sub_zero]
    rw [show y 0 + 1 / (2 * v) = y 0 - (-1 / (2 * v)) by ring]
    nlinarith [sq_nonneg (y 4 - (-Real.sqrt (4 * v ^ 2 - 1) / (4 * v)))]
  nlinarith [norm_nonneg (proj5To4 v y), norm_nonneg (y - pVI05 v)]

theorem rad4_proj5To4_pos {v : ℝ} {y : EuclideanSpace ℝ (Fin 5)}
    (hcon : constraint5 y = 0) (hlt : y 4 < y 2 + y 3) : 0 < rad4 v (proj5To4 v y) := by
  have hrad : rad4 v (proj5To4 v y) = (y 2 + y 3 - y 4) ^ 2 := by
    simp only [rad4_def, proj5To4_apply, Matrix.cons_val]
    rw [constraint5_def, sigmaSq5_def, omegaK5_def] at hcon; linear_combination hcon
  rw [hrad]; exact sq_pos_of_pos (by linarith)

/-- Reduced 4D vector field on the constraint chart `chartTo5 v`. -/
noncomputable def bianchi4VF (v : ℝ) (z : EuclideanSpace ℝ (Fin 4)) :
    EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 ![
    bianchi5VF v (chartTo5 v z) 0, bianchi5VF v (chartTo5 v z) 1,
    bianchi5VF v (chartTo5 v z) 2, bianchi5VF v (chartTo5 v z) 3
  ]

theorem bianchi4VF_def (v : ℝ) (z : EuclideanSpace ℝ (Fin 4)) :
    bianchi4VF v z = WithLp.toLp 2 ![
      bianchi5VF v (chartTo5 v z) 0, bianchi5VF v (chartTo5 v z) 1,
      bianchi5VF v (chartTo5 v z) 2, bianchi5VF v (chartTo5 v z) 3
    ] := by rfl

@[simp, grind =] theorem bianchi4VF_apply (v : ℝ) (z : EuclideanSpace ℝ (Fin 4)) (i : Fin 4) :
    bianchi4VF v z i = ![
      bianchi5VF v (chartTo5 v z) 0, bianchi5VF v (chartTo5 v z) 1,
      bianchi5VF v (chartTo5 v z) 2, bianchi5VF v (chartTo5 v z) 3
    ] i := by rfl

theorem bianchi4VF_zero {v : ℝ} (hv : 1 / 2 < v) : bianchi4VF v 0 = 0 := by
  refine PiLp.ext fun i ↦ ?_
  fin_cases i <;> simp [bianchi4VF_apply, chartTo5_zero hv, bianchi5VF_pVI05 hv, Matrix.cons_val]

theorem contDiffOn_rad4 (v : ℝ) (s : Set (EuclideanSpace ℝ (Fin 4))) :
    ContDiffOn ℝ ⊤ (rad4 v) s := by
  have c : ∀ i : Fin 4, ContDiffOn ℝ ⊤ (fun z : EuclideanSpace ℝ (Fin 4) ↦ z i) s :=
    fun i ↦ (contDiff_piLp_apply 2).contDiffOn
  exact (((contDiffOn_const.sub ((contDiffOn_const.add (c 0)).pow 2)).sub ((c 1).pow 2)).add
    ((contDiffOn_const.mul (c 2)).mul (contDiffOn_const.add (c 3))))

theorem contDiffOn_chartTo5 (v : ℝ) {s : Set (EuclideanSpace ℝ (Fin 4))}
    (hs : ∀ z ∈ s, rad4 v z ≠ 0) : ContDiffOn ℝ ⊤ (chartTo5 v) s := by
  rw [contDiffOn_piLp]
  have c : ∀ i : Fin 4, ContDiffOn ℝ ⊤ (fun z : EuclideanSpace ℝ (Fin 4) ↦ z i) s :=
    fun i ↦ (contDiff_piLp_apply 2).contDiffOn
  intro i; fin_cases i
  · exact contDiffOn_const.add (c 0)
  · exact c 1
  · exact c 2
  · exact contDiffOn_const.add (c 3)
  · exact (((c 2).add contDiffOn_const).add (c 3)).sub ((contDiffOn_rad4 v s).sqrt hs)

theorem contDiffAt_chartTo5_zero {v : ℝ} (hv : 1 / 2 < v) : ContDiffAt ℝ ⊤ (chartTo5 v) 0 := by
  obtain ⟨δ, hδ, hrad⟩ := exists_closedBall_rad4_pos hv
  exact (contDiffOn_chartTo5 v fun z hz ↦ (hrad z (ball_subset_closedBall hz)).ne').contDiffAt
    (Metric.ball_mem_nhds 0 hδ)

theorem contDiffOn_bianchi4VF (v : ℝ) {s : Set (EuclideanSpace ℝ (Fin 4))}
    (hs : ∀ z ∈ s, rad4 v z ≠ 0) : ContDiffOn ℝ ⊤ (bianchi4VF v) s := by
  have hc5 := (contDiff_bianchi5VF v).comp_contDiffOn (contDiffOn_chartTo5 v hs)
  rw [contDiffOn_piLp] at hc5 ⊢
  intro i
  fin_cases i
  · exact hc5 0
  · exact hc5 1
  · exact hc5 2
  · exact hc5 3

theorem contDiffAt_bianchi4VF_zero {v : ℝ} (hv : 1 / 2 < v) :
    ContDiffAt ℝ ⊤ (bianchi4VF v) 0 := by
  obtain ⟨δ, hδ, hrad⟩ := exists_closedBall_rad4_pos hv
  exact (contDiffOn_bianchi4VF v fun z hz ↦ (hrad z (ball_subset_closedBall hz)).ne').contDiffAt
    (Metric.ball_mem_nhds 0 hδ)

/-- Exact Fréchet derivative of `chartTo5 v` at `0`. -/
noncomputable def chartTo5DF (v : ℝ) : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 5) where
  toFun z := WithLp.toLp 2 ![z 0, z 1, z 2, z 3, -(1 / rVI0 v) * z 0 + z 3]
  map_add' _ _ := by
    refine euclidean_fin5_ext ?_ ?_ ?_ ?_ ?_ <;> simp [Matrix.cons_val]; ring
  map_smul' _ _ := by
    refine euclidean_fin5_ext ?_ ?_ ?_ ?_ ?_ <;> simp [Matrix.cons_val]; ring
  cont := by
    have hc := fun i : Fin 4 ↦ PiLp.continuous_apply 2 (fun _ : Fin 4 ↦ ℝ) i
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
    fin_cases i <;> continuity

@[simp, grind =] theorem chartTo5DF_apply (v : ℝ) (z : EuclideanSpace ℝ (Fin 4)) (i : Fin 5) :
    chartTo5DF v z i = ![z 0, z 1, z 2, z 3, -(1 / rVI0 v) * z 0 + z 3] i := by rfl

theorem hasFDerivAt_chartTo5_zero {v : ℝ} (hv : 1 / 2 < v) :
    HasFDerivAt (chartTo5 v) (chartTo5DF v) 0 := by
  have hv0 : v ≠ 0 := by linarith
  have hr0 : rVI0 v ≠ 0 := rVI0_ne_zero hv
  have hsq : Real.sqrt (rad4 v 0) = rVI0 v / (2 * v) := by
    rw [rad4_zero hv, Real.sqrt_sq (div_pos (rVI0_pos hv) (by linarith)).le]
  let p4 : Fin 4 → EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ :=
    fun i ↦ PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 ↦ ℝ) i
  let d := fun i : Fin 4 ↦
    PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 (E := fun _ : Fin 4 ↦ ℝ) (0 : EuclideanSpace ℝ (Fin 4)) i
  have hrad_raw := ((((hasFDerivAt_const (1 : ℝ) (0 : EuclideanSpace ℝ (Fin 4))).sub
    (hasFDerivAt_sq ((hasFDerivAt_const (-1 / (2 * v))
      (0 : EuclideanSpace ℝ (Fin 4))).add (d 0)))).sub
    (hasFDerivAt_sq (d 1))).add
    (((d 2).const_mul 4).mul ((hasFDerivAt_const (rVI0 v / (4 * v))
      (0 : EuclideanSpace ℝ (Fin 4))).add (d 3))))
  have hrad : HasFDerivAt (rad4 v) ((1 / v) • p4 0 + (rVI0 v / v) • p4 2) 0 := by
    refine (hrad_raw.congr_fderiv ?_).congr_of_eventuallyEq
      (Eventually.of_forall fun z ↦ by simp [rad4_def, Pi.add_apply, Pi.sub_apply, Pi.pow_apply])
    ext w; simp [p4]; field_simp [hv0]
  rw [← hasFDerivWithinAt_univ, hasFDerivWithinAt_piLp]
  intro i; rw [hasFDerivWithinAt_univ]
  fin_cases i
  · refine (((hasFDerivAt_const (-1 / (2 * v)) (0 : EuclideanSpace ℝ (Fin 4))).add
        (d 0)).congr_fderiv ?_).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ by simp [chartTo5_apply])
    ext w; simp [chartTo5DF_apply]
  · refine ((d 1).congr_fderiv ?_).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ by simp [chartTo5_apply])
    ext w; simp [chartTo5DF_apply]
  · refine ((d 2).congr_fderiv ?_).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ by simp [chartTo5_apply])
    ext w; simp [chartTo5DF_apply, Matrix.cons_val]
  · refine (((hasFDerivAt_const (rVI0 v / (4 * v)) (0 : EuclideanSpace ℝ (Fin 4))).add
        (d 3)).congr_fderiv ?_).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ by simp [chartTo5_apply])
    ext w; simp [chartTo5DF_apply, Matrix.cons_val]
  · have h4 := ((((d 2).add (hasFDerivAt_const (rVI0 v / (4 * v))
        (0 : EuclideanSpace ℝ (Fin 4)))).add (d 3)).sub
        (hrad.sqrt (rad4_zero_pos hv).ne'))
    refine (h4.congr_fderiv ?_).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ by simp [chartTo5_apply, Matrix.cons_val])
    ext w; simp [chartTo5DF_apply, Matrix.cons_val, hsq, p4]; field_simp [hv0, hr0]; ring

/-- Solutions of `bianchi4VF v` inside `{z | 0 < rad4 v z}` lift via `chartTo5 v` to constrained
solutions `IsSolution5On v (chartTo5 v ∘ z) s`. -/
theorem isSolution5On_comp_chartTo5 {v : ℝ} {z : ℝ → EuclideanSpace ℝ (Fin 4)} {s : Set ℝ}
    (hz_ode : IsIntegralCurveOn z (fun _ w ↦ bianchi4VF v w) s)
    (hz_rad : ∀ t ∈ s, 0 < rad4 v (z t)) :
    IsSolution5On v (chartTo5 v ∘ z) s := fun t ht ↦ by
  have hcon : constraint5 (chartTo5 v (z t)) = 0 := constraint5_chartTo5 (hz_rad t ht).le
  refine ⟨?_, hcon⟩
  rw [hasDerivWithinAt_euclidean_iff]
  have hdz := hasDerivWithinAt_euclidean_iff.mp (hz_ode t ht)
  have hrad_deriv : HasDerivWithinAt (fun τ ↦ rad4 v (z τ))
      (-2 * chartTo5 v (z t) 0 * bianchi5VF v (chartTo5 v (z t)) 0 -
        2 * chartTo5 v (z t) 1 * bianchi5VF v (chartTo5 v (z t)) 1 +
        4 * bianchi5VF v (chartTo5 v (z t)) 2 * chartTo5 v (z t) 3 +
        4 * chartTo5 v (z t) 2 * bianchi5VF v (chartTo5 v (z t)) 3) s t := by
    have h0 := ((hasDerivWithinAt_const t s (-1 / (2 * v))).add (hdz 0)).pow 2
    have h1 := (hdz 1).pow 2
    have h23 := ((hdz 2).const_mul 4).mul ((hasDerivWithinAt_const t s (rVI0 v / (4 * v))).add
      (hdz 3))
    refine (((((hasDerivWithinAt_const t s 1).sub h0).sub h1).add h23).congr_deriv ?_).congr
      (fun τ _ ↦ by simp [rad4_def]) (by simp [rad4_def])
    simp only [Nat.cast_ofNat, Pi.add_apply, bianchi4VF_apply, chartTo5_apply, Matrix.cons_val]
    ring
  intro i; fin_cases i
  · exact ((hasDerivWithinAt_const t s (-1 / (2 * v))).add (hdz 0)).congr_deriv
      (by simp [bianchi4VF_apply])
  · exact (hdz 1).congr_deriv (by simp [bianchi4VF_apply])
  · exact (hdz 2).congr_deriv (by simp [bianchi4VF_apply])
  · exact ((hasDerivWithinAt_const t s (rVI0 v / (4 * v))).add (hdz 3)).congr_deriv
      (by simp [bianchi4VF_apply])
  · have hsq_pos : 0 < Real.sqrt (rad4 v (z t)) := Real.sqrt_pos.mpr (hz_rad t ht)
    have hsq_eq : Real.sqrt (rad4 v (z t)) =
        chartTo5 v (z t) 2 + chartTo5 v (z t) 3 - chartTo5 v (z t) 4 := by
      simp [chartTo5_apply, Matrix.cons_val]; ring
    have h4 := (((hdz 2).add (hasDerivWithinAt_const t s (rVI0 v / (4 * v)))).add (hdz 3)).sub
      (hrad_deriv.sqrt (hz_rad t ht).ne')
    refine h4.congr_deriv ?_
    have hne : chartTo5 v (z t) 2 + chartTo5 v (z t) 3 - chartTo5 v (z t) 4 ≠ 0 := by
      rw [← hsq_eq]; exact hsq_pos.ne'
    have hrel : -2 * chartTo5 v (z t) 0 * bianchi5VF v (chartTo5 v (z t)) 0 -
        2 * chartTo5 v (z t) 1 * bianchi5VF v (chartTo5 v (z t)) 1 +
        4 * bianchi5VF v (chartTo5 v (z t)) 2 * chartTo5 v (z t) 3 +
        4 * chartTo5 v (z t) 2 * bianchi5VF v (chartTo5 v (z t)) 3 =
        2 * (chartTo5 v (z t) 2 + chartTo5 v (z t) 3 - chartTo5 v (z t) 4) *
          (bianchi5VF v (chartTo5 v (z t)) 2 + bianchi5VF v (chartTo5 v (z t)) 3 -
            bianchi5VF v (chartTo5 v (z t)) 4) := by
      have hy_con := hcon
      simp only [constraint5_def, sigmaSq5_def, omegaK5_def] at hy_con
      simp only [bianchi5VF_apply, Matrix.cons_val, shearForcePlus5_def, shearForceMinus5_def,
        sigmaSq5_def]
      linear_combination
        -8 * v * (chartTo5 v (z t) 0 ^ 2 + chartTo5 v (z t) 1 ^ 2) * hy_con
    simp only [bianchi4VF_apply, Matrix.cons_val, hsq_eq]
    rw [hrel]; change _ = bianchi5VF v (chartTo5 v (z t)) 4; field_simp [hne]; ring

/-- Constrained 5D solutions staying in `{y 4 < y 2 + y 3}` project via `proj5To4 v` to
integral curves of `bianchi4VF v`. -/
theorem isIntegralCurveOn_proj5To4_of_isSolution5On {v : ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin 5)} {s : Set ℝ}
    (hγ : IsSolution5On v γ s) (hlt : ∀ t ∈ s, γ t 4 < γ t 2 + γ t 3) :
    IsIntegralCurveOn (proj5To4 v ∘ γ) (fun _ w ↦ bianchi4VF v w) s := fun t ht ↦ by
  have hd := hasDerivWithinAt_euclidean_iff.mp (hγ t ht).1
  have hchart : chartTo5 v (proj5To4 v (γ t)) = γ t :=
    chartTo5_proj5To4 (hγ t ht).2 (hlt t ht)
  rw [hasDerivWithinAt_euclidean_iff]
  intro i; fin_cases i
  · exact ((hd 0).add (hasDerivWithinAt_const t s (1 / (2 * v)))).congr_deriv
      (by simp [bianchi4VF_apply, hchart])
  · exact (hd 1).congr_deriv (by simp [bianchi4VF_apply, hchart])
  · exact (hd 2).congr_deriv (by simp [bianchi4VF_apply, hchart])
  · exact ((hd 3).sub (hasDerivWithinAt_const t s (rVI0 v / (4 * v)))).congr_deriv
      (by simp [bianchi4VF_apply, hchart])

end ConstraintChart

/-! ### 3. 4D Linearization, Rank-1 Projection, and Hyperbolic Exponential Dichotomy -/

section ExponentialDichotomy4D

/-- 4D strong-stable eigenvector `e₄` projecting to `e_{ss}` under `chartTo5DF v`. -/
noncomputable def strongStableEigenvector4 (v : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 ![0, 1, (8 * v ^ 2 + 1) / (Real.sqrt 3 * rVI0 v), Real.sqrt 3 * rVI0 v / 6]

theorem strongStableEigenvector4_def (v : ℝ) :
    strongStableEigenvector4 v =
      WithLp.toLp 2 ![0, 1, (8 * v ^ 2 + 1) / (Real.sqrt 3 * rVI0 v), Real.sqrt 3 * rVI0 v / 6] :=
  by rfl

@[simp, grind =] theorem strongStableEigenvector4_apply (v : ℝ) (i : Fin 4) :
    strongStableEigenvector4 v i =
      ![0, 1, (8 * v ^ 2 + 1) / (Real.sqrt 3 * rVI0 v), Real.sqrt 3 * rVI0 v / 6] i := by rfl

theorem strongStableEigenvector4_ne_zero (v : ℝ) : strongStableEigenvector4 v ≠ 0 := by
  intro h
  have h1 : strongStableEigenvector4 v 1 = (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    congrArg (fun x : EuclideanSpace ℝ (Fin 4) ↦ x 1) h
  simp at h1

theorem strongStableEigenvector4_coord2_pos {v : ℝ} (hv : 1 / 2 < v) :
    0 < strongStableEigenvector4 v 2 := by
  simp only [strongStableEigenvector4_apply, Matrix.cons_val]
  exact div_pos (by positivity) (mul_pos (Real.sqrt_pos.mpr (by norm_num)) (rVI0_pos hv))

theorem chartTo5DF_strongStableEigenvector4 (v : ℝ) :
    chartTo5DF v (strongStableEigenvector4 v) = strongStableEigenvector5 v := by
  refine euclidean_fin5_ext ?_ ?_ ?_ ?_ ?_ <;>
    simp [chartTo5DF_apply, strongStableEigenvector4_apply, strongStableEigenvector5_apply,
      Matrix.cons_val]

/-- Exact 4D Jacobian `A` of `bianchi4VF v` at `0`. -/
noncomputable def bianchi4DF (v : ℝ) :
    EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) where
  toFun z := WithLp.toLp 2 ![
    ((4 * v ^ 2 - 1) / v) * z 0,
    -(Real.sqrt 3 / v) * z 0 + ((4 * v ^ 2 - 1) / v) * z 1 -
      (Real.sqrt 3 * rVI0 v / v) * z 2 + (2 * Real.sqrt 3 * rVI0 v / v) * z 3,
    (-3 / v) * z 2,
    (rVI0 v / (2 * v)) * z 0 - (Real.sqrt 3 * rVI0 v / (2 * v)) * z 1
  ]
  map_add' _ _ := by
    refine PiLp.ext fun i ↦ ?_; fin_cases i <;> (simp [Matrix.cons_val]; ring)
  map_smul' _ _ := by
    refine PiLp.ext fun i ↦ ?_; fin_cases i <;> (simp [Matrix.cons_val]; ring)
  cont := by
    have hc := fun i : Fin 4 ↦ PiLp.continuous_apply 2 (fun _ : Fin 4 ↦ ℝ) i
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
    fin_cases i <;> simp only [Fin.isValue] <;> continuity

@[simp, grind =] theorem bianchi4DF_apply (v : ℝ) (z : EuclideanSpace ℝ (Fin 4)) (i : Fin 4) :
    bianchi4DF v z i = ![
      ((4 * v ^ 2 - 1) / v) * z 0,
      -(Real.sqrt 3 / v) * z 0 + ((4 * v ^ 2 - 1) / v) * z 1 -
        (Real.sqrt 3 * rVI0 v / v) * z 2 + (2 * Real.sqrt 3 * rVI0 v / v) * z 3,
      (-3 / v) * z 2,
      (rVI0 v / (2 * v)) * z 0 - (Real.sqrt 3 * rVI0 v / (2 * v)) * z 1
    ] i := by rfl

theorem hasFDerivAt_bianchi4VF_zero {v : ℝ} (hv : 1 / 2 < v) :
    HasFDerivAt (bianchi4VF v) (bianchi4DF v) 0 := by
  have hv0 : v ≠ 0 := by linarith
  have hr0 : rVI0 v ≠ 0 := rVI0_ne_zero hv
  have hrsq : rVI0 v ^ 2 = 4 * v ^ 2 - 1 := rVI0_sq hv
  have hcomp : HasFDerivAt (fun z ↦ bianchi5VF v (chartTo5 v z))
      ((bianchi5DF v).comp (chartTo5DF v)) 0 := by
    have h5 := hasFDerivAt_bianchi5VF_pVI05 hv
    rw [← chartTo5_zero hv] at h5
    exact h5.comp 0 (hasFDerivAt_chartTo5_zero hv)
  rw [← hasFDerivWithinAt_univ, hasFDerivWithinAt_piLp]
  refine fun i ↦ match i with
  | 0 => ?_
  | 1 => ?_
  | 2 => ?_
  | 3 => ?_
  · rw [hasFDerivWithinAt_univ]
    have hi := (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 (E := fun _ : Fin 5 ↦ ℝ)
      (bianchi5VF v (chartTo5 v 0)) (0 : Fin 4).castSucc).comp 0 hcomp
    refine (hi.congr_fderiv ?_).congr_of_eventuallyEq (Eventually.of_forall fun z ↦ ?_)
    · ext w
      simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, PiLp.proj_apply,
        Fin.castSucc_zero, Fin.isValue, bianchi4DF_apply, bianchi5DF_apply, chartTo5DF_apply,
        Matrix.cons_val_zero, Matrix.cons_val]
      field_simp [hv0, hr0]; ring
    · simp [bianchi4VF_apply]
  · rw [hasFDerivWithinAt_univ]
    have hi := (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 (E := fun _ : Fin 5 ↦ ℝ)
      (bianchi5VF v (chartTo5 v 0)) (1 : Fin 4).castSucc).comp 0 hcomp
    refine (hi.congr_fderiv ?_).congr_of_eventuallyEq (Eventually.of_forall fun z ↦ ?_)
    · ext w
      simp [bianchi4DF_apply, bianchi5DF_apply, chartTo5DF_apply]
      field_simp [hv0, hr0]; ring
    · simp [bianchi4VF_apply]
  · rw [hasFDerivWithinAt_univ]
    have hi := (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 (E := fun _ : Fin 5 ↦ ℝ)
      (bianchi5VF v (chartTo5 v 0)) (2 : Fin 4).castSucc).comp 0 hcomp
    refine (hi.congr_fderiv ?_).congr_of_eventuallyEq (Eventually.of_forall fun z ↦ ?_)
    · ext w
      simp [bianchi4DF_apply, bianchi5DF_apply, chartTo5DF_apply]
    · simp [bianchi4VF_apply]
  · rw [hasFDerivWithinAt_univ]
    have hi := (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 (E := fun _ : Fin 5 ↦ ℝ)
      (bianchi5VF v (chartTo5 v 0)) (3 : Fin 4).castSucc).comp 0 hcomp
    refine (hi.congr_fderiv ?_).congr_of_eventuallyEq (Eventually.of_forall fun z ↦ ?_)
    · ext w
      simp [bianchi4DF_apply, bianchi5DF_apply, chartTo5DF_apply]
    · simp [bianchi4VF_apply]

theorem bianchi4DF_strongStableEigenvector4 {v : ℝ} (hv : 1 / 2 < v) :
    bianchi4DF v (strongStableEigenvector4 v) = (-3 / v) • strongStableEigenvector4 v := by
  have hv0 : v ≠ 0 := by linarith
  have hr0 : rVI0 v ≠ 0 := rVI0_ne_zero hv
  have hs3 : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hrsq : rVI0 v ^ 2 = 4 * v ^ 2 - 1 := rVI0_sq hv
  refine PiLp.ext fun i ↦ match i with
  | 0 => ?_
  | 1 => ?_
  | 2 => ?_
  | 3 => ?_
  · simp [bianchi4DF_apply, strongStableEigenvector4_apply]
  · simp only [Fin.isValue, bianchi4DF_apply, PiLp.smul_apply, smul_eq_mul,
      strongStableEigenvector4_apply, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val]
    field_simp [hv0, hr0, hs3]; ring_nf; rw [hsq3, hrsq]; ring
  · simp [bianchi4DF_apply, strongStableEigenvector4_apply]
  · simp [bianchi4DF_apply, strongStableEigenvector4_apply]; ring

/-- Rank-1 spectral projection `P z = (z 2 / e₄ 2) • e₄` onto `span {e₄}`. -/
noncomputable def strongStableProj4 (v : ℝ) :
    EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) where
  toFun z := (z 2 / strongStableEigenvector4 v 2) • strongStableEigenvector4 v
  map_add' x y := by simp only [PiLp.add_apply, add_div, add_smul]
  map_smul' c x := by
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, mul_div_assoc, smul_smul]
  cont := (((PiLp.continuous_apply 2 (fun _ : Fin 4 ↦ ℝ) 2).div_const _).smul continuous_const)

@[simp, grind =] theorem strongStableProj4_apply (v : ℝ) (z : EuclideanSpace ℝ (Fin 4)) :
    strongStableProj4 v z = (z 2 / strongStableEigenvector4 v 2) • strongStableEigenvector4 v :=
  by rfl

theorem strongStableProj4_smul_eigenvector4 {v : ℝ} (hv : 1 / 2 < v) (s : ℝ) :
    strongStableProj4 v (s • strongStableEigenvector4 v) = s • strongStableEigenvector4 v := by
  have he2 : strongStableEigenvector4 v 2 ≠ 0 := (strongStableEigenvector4_coord2_pos hv).ne'
  rw [strongStableProj4_apply, PiLp.smul_apply, smul_eq_mul, mul_div_cancel_right₀ s he2]

theorem isIdempotentElem_strongStableProj4 {v : ℝ} (hv : 1 / 2 < v) :
    IsIdempotentElem (strongStableProj4 v) := by
  ext1 z
  change strongStableProj4 v (strongStableProj4 v z) = strongStableProj4 v z
  nth_rw 2 [strongStableProj4_apply]
  rw [strongStableProj4_smul_eigenvector4 hv, ← strongStableProj4_apply]

theorem commute_bianchi4DF_strongStableProj4 {v : ℝ} (hv : 1 / 2 < v) :
    Commute (bianchi4DF v) (strongStableProj4 v) := by
  ext1 z
  change bianchi4DF v (strongStableProj4 v z) = strongStableProj4 v (bianchi4DF v z)
  rw [strongStableProj4_apply, map_smul, bianchi4DF_strongStableEigenvector4 hv,
    strongStableProj4_apply]
  have h2 : bianchi4DF v z 2 = (-3 / v) * z 2 := by simp [bianchi4DF_apply]
  rw [h2, mul_div_assoc, smul_smul]
  congr 1; ring

theorem mem_range_strongStableProj4_iff {v : ℝ} (hv : 1 / 2 < v) (w : EuclideanSpace ℝ (Fin 4)) :
    w ∈ Set.range (strongStableProj4 v) ↔ ∃ s : ℝ, w = s • strongStableEigenvector4 v := by
  refine ⟨fun ⟨z, hz⟩ ↦ ⟨z 2 / strongStableEigenvector4 v 2, hz.symm⟩, fun ⟨s, hs⟩ ↦
    ⟨s • strongStableEigenvector4 v, hs ▸ strongStableProj4_smul_eigenvector4 hv s⟩⟩

private noncomputable def unstableSplitOp4 (v : ℝ) :
    EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  (-bianchi4DF v) * (1 - strongStableProj4 v) - strongStableProj4 v

private noncomputable def unstableCharPoly4 (v : ℝ) : ℝ[X] :=
  let c₀ : ℝ := (4 * v ^ 2 - 1) / v
  let c₁ : ℝ := 3 * c₀ / v
  (Polynomial.X + Polynomial.C 1) * (Polynomial.X + Polynomial.C c₀) *
    (Polynomial.X ^ 2 + Polynomial.C c₀ * Polynomial.X + Polynomial.C c₁)

private theorem aeval_unstableSplitOp4_eq_zero {v : ℝ} (hv : 1 / 2 < v) :
    Polynomial.aeval (unstableSplitOp4 v) (unstableCharPoly4 v) = 0 := by
  have hv0 : v ≠ 0 := by linarith
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hrsq : rVI0 v ^ 2 = 4 * v ^ 2 - 1 := rVI0_sq hv
  have he2 : strongStableEigenvector4 v 2 ≠ 0 := (strongStableEigenvector4_coord2_pos hv).ne'
  let A := bianchi4DF v
  let P := strongStableProj4 v
  let Q := (1 : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) - P
  let B := unstableSplitOp4 v
  let c₀ : ℝ := (4 * v ^ 2 - 1) / v
  let c₁ : ℝ := 3 * c₀ / v
  have hP : IsIdempotentElem P := isIdempotentElem_strongStableProj4 hv
  have hAP : Commute A P := commute_bianchi4DF_strongStableProj4 hv
  have hQP : Q * P = 0 := by simp [Q, sub_mul, hP.eq]
  have hPQ : P * Q = 0 := by simp [Q, mul_sub, hP.eq]
  have hQQ : Q * Q = Q := hP.one_sub.eq
  have hBP : (B + 1) * P = 0 := by
    have h1 : B * P = -P := by
      dsimp only [B, unstableSplitOp4]
      rw [sub_mul, mul_assoc, hQP, mul_zero, zero_sub, hP.eq]
    rw [add_mul, one_mul, h1, neg_add_cancel]
  have hBw : ∀ w : EuclideanSpace ℝ (Fin 4), B (Q w) = -(A (Q w)) := fun w ↦ by
    have hPw : P (Q w) = 0 := by
      change (P * Q) w = 0
      rw [hPQ, zero_apply]
    have hQw : Q (Q w) = Q w := by
      change (Q * Q) w = Q w
      rw [hQQ]
    dsimp only [B, unstableSplitOp4]
    change ((-A) (Q (Q w))) - P (Q w) = -(A (Q w))
    rw [hQw, hPw, sub_zero, neg_apply]
  have hQ2 : ∀ w : EuclideanSpace ℝ (Fin 4), (Q w) 2 = 0 := fun w ↦ by
    dsimp only [Q, P]
    rw [sub_apply, one_apply_eq_self, PiLp.sub_apply, strongStableProj4_apply,
      PiLp.smul_apply, smul_eq_mul, div_mul_cancel₀ _ he2, sub_self]
  have hBu : ∀ u : EuclideanSpace ℝ (Fin 4), u 0 = 0 → u 2 = 0 →
      (B ^ 2 + c₀ • B + c₁ • (1 : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))) u =
        0 := fun u hu0 hu2 ↦ by
    have hPu : P u = 0 := by simp [P, strongStableProj4_apply, hu2]
    have hQu : Q u = u := by simp [Q, hPu]
    have hAu0 : (A u) 0 = 0 := by simp [A, bianchi4DF_apply, hu0]
    have hAu2 : (A u) 2 = 0 := by simp [A, bianchi4DF_apply, hu2]
    have hPAu : P (A u) = 0 := by simp [P, strongStableProj4_apply, hAu2]
    have hQAu : Q (A u) = A u := by simp [Q, hPAu]
    have hBu1 : B u = -(A u) := by rw [← hQu, hBw u, hQu]
    have hBu2 : (B ^ 2) u = A (A u) := by
      change B (B u) = A (A u)
      rw [hBu1, map_neg, ← hQAu, hBw, hQAu, neg_neg]
    have hAquad : A (A u) - c₀ • A u + c₁ • u = 0 := by
      refine PiLp.ext fun i ↦ ?_
      fin_cases i
      · simp [A, bianchi4DF_apply, hu0]
      · simp [A, bianchi4DF_apply, hu0, hu2, c₀, c₁]
        field_simp [hv0]; ring_nf; rw [hsq3, hrsq]; ring
      · simp [A, bianchi4DF_apply, hu2]
      · simp [A, bianchi4DF_apply, hu0, hu2, c₀, c₁]
        field_simp [hv0]; ring_nf; rw [hsq3, hrsq]; ring
    change (B ^ 2) u + c₀ • B u + c₁ • u = 0
    rw [hBu2, hBu1, smul_neg]
    simpa [sub_eq_add_neg] using hAquad
  ext z
  have hsplit : z = P z + Q z := by simp [Q]
  rw [hsplit, map_add]
  have h1 : Polynomial.aeval B (unstableCharPoly4 v) (P z) = 0 := by
    have hp : unstableCharPoly4 v =
        ((Polynomial.X + Polynomial.C c₀) *
          (Polynomial.X ^ 2 + Polynomial.C c₀ * Polynomial.X + Polynomial.C c₁)) *
        (Polynomial.X + Polynomial.C 1) := by
      dsimp only [unstableCharPoly4]; ring
    rw [hp, map_mul, mul_apply_eq_comp]
    have hBPz : Polynomial.aeval B ((Polynomial.X + Polynomial.C 1 : ℝ[X])) (P z) = 0 := by
      rw [map_add, Polynomial.aeval_X, Polynomial.aeval_C, map_one]
      change ((B + 1) * P) z = 0
      rw [hBP, zero_apply]
    rw [hBPz, map_zero]
  have h2 : Polynomial.aeval B (unstableCharPoly4 v) (Q z) = 0 := by
    have hp : unstableCharPoly4 v =
        (Polynomial.X + Polynomial.C 1) *
          ((Polynomial.X ^ 2 + Polynomial.C c₀ * Polynomial.X + Polynomial.C c₁) *
          (Polynomial.X + Polynomial.C c₀)) := by
      dsimp only [unstableCharPoly4]; ring
    rw [hp, map_mul, map_mul]
    let u := Polynomial.aeval B (Polynomial.X + Polynomial.C c₀) (Q z)
    change Polynomial.aeval B (Polynomial.X + Polynomial.C 1)
      (Polynomial.aeval B (Polynomial.X ^ 2 + Polynomial.C c₀ * Polynomial.X + Polynomial.C c₁) u) =
      0
    have hu_eq : u = B (Q z) + c₀ • Q z := by
      simp [u, Algebra.algebraMap_eq_smul_one]
    have hu0 : u 0 = 0 := by rw [hu_eq]; simp [hBw, A, bianchi4DF_apply, c₀]
    have hu2 : u 2 = 0 := by rw [hu_eq]; simp [hBw, A, bianchi4DF_apply, hQ2 z]
    have hqu : Polynomial.aeval B
        (Polynomial.X ^ 2 + Polynomial.C c₀ * Polynomial.X + Polynomial.C c₁) u = 0 := by
      simpa [Algebra.algebraMap_eq_smul_one, smul_mul_assoc] using hBu u hu0 hu2
    rw [hqu, map_zero]
  rw [h1, h2, add_zero, zero_apply]

private theorem unstableCharPoly4_roots_re_neg {v : ℝ} (hv : 1 / 2 < v) :
    ∀ z : ℂ, Polynomial.aeval z (unstableCharPoly4 v) = 0 → z.re < 0 := by
  have hvpos : 0 < v := by linarith
  have hc0 : 0 < (4 * v ^ 2 - 1) / v := div_pos (by nlinarith) hvpos
  have hc1 : 0 < 3 * ((4 * v ^ 2 - 1) / v) / v := div_pos (mul_pos (by norm_num) hc0) hvpos
  intro z hz
  simp only [unstableCharPoly4, map_mul, map_add, map_pow, Polynomial.aeval_X, Polynomial.aeval_C,
    Complex.coe_algebraMap, mul_eq_zero] at hz
  rcases hz with (hz | hz) | hz
  · have : z = -1 := eq_neg_of_add_eq_zero_left hz
    rw [this]; norm_num
  · have : z = -(((4 * v ^ 2 - 1) / v : ℝ) : ℂ) := eq_neg_of_add_eq_zero_left hz
    rw [this, Complex.neg_re, Complex.ofReal_re]; linarith
  · by_cases him : z.im = 0
    · have hz_eq : z = (z.re : ℂ) := Complex.ext rfl (by simp [him])
      rw [hz_eq] at hz
      norm_cast at hz
      nlinarith [sq_nonneg z.re]
    · have him_eq := congrArg Complex.im hz
      rw [pow_two z, Complex.zero_im] at him_eq
      simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re,
        zero_mul, add_zero] at him_eq
      have hlin : (2 * z.re + (4 * v ^ 2 - 1) / v) * z.im = 0 := by
        linear_combination him_eq
      have hzero := (mul_eq_zero.mp hlin).resolve_right him
      linarith

private theorem exp_unstableSplitOp4_comp_proj {v : ℝ} (hv : 1 / 2 < v) (s : ℝ)
    (z : EuclideanSpace ℝ (Fin 4)) :
    NormedSpace.exp (s • unstableSplitOp4 v)
        ((1 - strongStableProj4 v) z) =
      NormedSpace.exp ((-s) • bianchi4DF v) ((1 - strongStableProj4 v) z) := by
  let A := bianchi4DF v
  let P := strongStableProj4 v
  let Q := (1 : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) - P
  let B := unstableSplitOp4 v
  have hP : IsIdempotentElem P := isIdempotentElem_strongStableProj4 hv
  have hAP : Commute A P := commute_bianchi4DF_strongStableProj4 hv
  have hAQ : Commute (-A) Q := ((Commute.one_right _).sub_right hAP).neg_left
  have hPQ : P * Q = 0 := by simp [Q, mul_sub, hP.eq]
  have hQQ : Q * Q = Q := hP.one_sub.eq
  have hBQ : ∀ w, B (Q w) = (-A) (Q w) := fun w ↦ by
    have hPw : P (Q w) = 0 := by
      change (P * Q) w = 0
      rw [hPQ, zero_apply]
    have hQw : Q (Q w) = Q w := by
      change (Q * Q) w = Q w
      rw [hQQ]
    dsimp only [B, unstableSplitOp4]
    change (-A) (Q (Q w)) - P (Q w) = (-A) (Q w)
    rw [hQw, hPw, sub_zero]
  have hpow : ∀ n : ℕ, ∀ w, (B ^ n) (Q w) = ((-A) ^ n) (Q w) := by
    intro n; induction n with
    | zero => intro w; simp
    | succ n ih =>
      intro w
      have hcomm : (-A) (Q w) = Q ((-A) w) :=
        congrArg (fun f : _ →L[ℝ] _ ↦ f w) hAQ.eq
      calc (B ^ (n + 1)) (Q w)
          = (B ^ n) (B (Q w)) := by rw [pow_succ]; rfl
        _ = (B ^ n) ((-A) (Q w)) := by rw [hBQ]
        _ = (B ^ n) (Q ((-A) w)) := by rw [hcomm]
        _ = ((-A) ^ n) (Q ((-A) w)) := ih ((-A) w)
        _ = ((-A) ^ n) ((-A) (Q w)) := by rw [← hcomm]
        _ = ((-A) ^ (n + 1)) (Q w) := by rw [pow_succ]; rfl
  have hs1 : NormedSpace.exp (s • B) (Q z) =
      ∑' n : ℕ, ((n.factorial : ℝ)⁻¹) • ((s • B) ^ n) (Q z) := by
    rw [NormedSpace.exp_eq_tsum (𝕂 := ℝ)]
    exact (ContinuousLinearMap.apply ℝ _ (Q z)).map_tsum
      (NormedSpace.expSeries_summable' (s • B))
  have hs2 : NormedSpace.exp ((-s) • A) (Q z) =
      ∑' n : ℕ, ((n.factorial : ℝ)⁻¹) • (((-s) • A) ^ n) (Q z) := by
    rw [NormedSpace.exp_eq_tsum (𝕂 := ℝ)]
    exact (ContinuousLinearMap.apply ℝ _ (Q z)).map_tsum
      (NormedSpace.expSeries_summable' ((-s) • A))
  rw [hs1, hs2]
  refine tsum_congr fun n ↦ ?_
  simp only [smul_pow, smul_apply, hpow n]
  rw [← neg_one_smul ℝ A, smul_pow, smul_apply, neg_pow s]
  simp only [smul_smul]
  congr 1; ring

/-- Exponential dichotomy constants and bounds for `bianchi4DF v` with projection
`strongStableProj4 v` when `v > 1 / 2`. -/
theorem exists_dichotomy_bianchi4DF {v : ℝ} (hv : 1 / 2 < v) :
    ∃ K α : ℝ≥0, 0 < K ∧ 0 < α ∧
      (∀ t : ℝ, 0 ≤ t → ∀ z : EuclideanSpace ℝ (Fin 4),
        ‖NormedSpace.exp (t • bianchi4DF v) (strongStableProj4 v z)‖ ≤
          K * Real.exp (-α * t) * ‖z‖) ∧
      (∀ t : ℝ, t ≤ 0 → ∀ z : EuclideanSpace ℝ (Fin 4),
        ‖NormedSpace.exp (t • bianchi4DF v) (z - strongStableProj4 v z)‖ ≤
          K * Real.exp (α * t) * ‖z‖) := by
  have hvpos : 0 < v := by linarith
  obtain ⟨Ku, αu, hKu, hαu, hB⟩ := (unstableSplitOp4 v).exists_norm_exp_smul_le_of_aeval_eq_zero
    (aeval_unstableSplitOp4_eq_zero hv) (unstableCharPoly4_roots_re_neg hv)
  let P := strongStableProj4 v
  let Q := (1 : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) - P
  let K : ℝ≥0 := max ‖P‖₊ (max (⟨Ku, hKu.le⟩ * ‖Q‖₊) 1)
  let α : ℝ≥0 := min ⟨3 / v, div_nonneg (by norm_num) hvpos.le⟩ ⟨αu, hαu.le⟩
  have hK : 0 < K := lt_of_lt_of_le zero_lt_one ((le_max_right _ _).trans (le_max_right _ _))
  have hα : 0 < α := lt_min (by exact_mod_cast div_pos (by norm_num) hvpos) hαu
  refine ⟨K, α, hK, hα, fun t ht z ↦ ?_, fun t ht z ↦ ?_⟩
  · have hAPz : (t • bianchi4DF v) (P z) = ((-3 / v) * t) • P z := by
      simp only [smul_apply, P, strongStableProj4_apply, map_smul,
        bianchi4DF_strongStableEigenvector4 hv, smul_smul]
      ring_nf
    have hexp := ContinuousLinearMap.exp_apply_of_apply_eq_smul (t • bianchi4DF v) hAPz
    rw [hexp, ← Real.exp_eq_exp_ℝ, norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _), mul_comm]
    have hK_P : ‖P‖ ≤ K := by exact_mod_cast (le_max_left ‖P‖₊ _ : ‖P‖₊ ≤ K)
    have hα_s : (α : ℝ) ≤ 3 / v := by exact_mod_cast min_le_left _ _
    have hexp_le : Real.exp ((-3 / v) * t) ≤ Real.exp (-(α : ℝ) * t) := by
      apply Real.exp_le_exp.mpr
      rw [show (-3 / v) * t = -(3 / v) * t by ring]
      exact mul_le_mul_of_nonneg_right (neg_le_neg hα_s) ht
    calc ‖P z‖ * Real.exp ((-3 / v) * t)
        ≤ (‖P‖ * ‖z‖) * Real.exp ((-3 / v) * t) :=
          mul_le_mul_of_nonneg_right (P.le_opNorm z) (Real.exp_nonneg _)
      _ ≤ (K * ‖z‖) * Real.exp (-(α : ℝ) * t) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hK_P (norm_nonneg z)) hexp_le
            (Real.exp_nonneg _) (mul_nonneg K.coe_nonneg (norm_nonneg z))
      _ = K * Real.exp (-α * t) * ‖z‖ := by ring
  · have hQz : z - P z = Q z := rfl
    rw [hQz, ← show (-(-t)) • bianchi4DF v = t • bianchi4DF v by simp,
      ← exp_unstableSplitOp4_comp_proj hv (-t) z]
    have hst : 0 ≤ -t := neg_nonneg.mpr ht
    have hK_Q : Ku * ‖Q‖ ≤ K := by
      exact_mod_cast (show (⟨Ku, hKu.le⟩ * ‖Q‖₊ : ℝ≥0) ≤ K from
        (le_max_left _ (1 : ℝ≥0)).trans (le_max_right ‖P‖₊ _))
    have hα_u : (α : ℝ) ≤ αu := by exact_mod_cast min_le_right _ _
    have hexp_le : Real.exp (-αu * (-t)) ≤ Real.exp ((α : ℝ) * t) := by
      apply Real.exp_le_exp.mpr
      rw [show -αu * (-t) = αu * t by ring]
      exact mul_le_mul_of_nonpos_right hα_u ht
    calc ‖NormedSpace.exp ((-t) • unstableSplitOp4 v) (Q z)‖
        ≤ ‖NormedSpace.exp ((-t) • unstableSplitOp4 v)‖ * ‖Q z‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ (Ku * Real.exp (-αu * (-t))) * (‖Q‖ * ‖z‖) :=
          mul_le_mul (hB (-t) hst) (Q.le_opNorm z) (norm_nonneg _) (by positivity)
      _ = (Ku * ‖Q‖) * Real.exp (-αu * (-t)) * ‖z‖ := by ring
      _ ≤ K * Real.exp ((α : ℝ) * t) * ‖z‖ := by
          gcongr

end ExponentialDichotomy4D

end Papers.arxiv_2603_13104
