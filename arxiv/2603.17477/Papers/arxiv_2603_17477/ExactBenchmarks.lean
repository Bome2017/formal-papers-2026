module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Changjian Xie, "A New Fractional Step
   Structure Preserving Method for The Landau-Lifshitz-Gilbert Equation", arXiv:2603.17477 (v1),
   https://arxiv.org/abs/2603.17477. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_17477.ContinuousLLG

import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Exact Damped Spin-Wave Solution, Section 4 Benchmarks & Initial Profiles

This module formalizes the exact non-constant 1D periodic spin-wave solution of the damped
Landau–Lifshitz–Gilbert (LLG) equation (`α > 0`), together with the Section 4.1 1D and 3D
manufactured exact magnetization benchmarks and Section 4.2–4.3 unit-sphere initial magnetization
profiles (`arXiv:2603.17477v1`), all proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2603_17477.dampedSpinWaveMag1D`,
  `Papers.arxiv_2603_17477.dampedSpinWaveMagBox1D`,
  `Papers.arxiv_2603_17477.isLLGSolutionOn_dampedSpinWaveMag1D`,
  `Papers.arxiv_2603_17477.antitone_dirichletEnergyBox_dampedSpinWaveMagBox1D`:
  exact non-constant smooth 1D periodic damped LLG spin-wave solution (`α > 0`).
* `Papers.arxiv_2603_17477.polyFactor`, `Papers.arxiv_2603_17477.exactMag1D`,
  `Papers.arxiv_2603_17477.exactMag3D`: Section 4.1 forced homogeneous-Neumann benchmarks.
* `Papers.arxiv_2603_17477.initMag1DPoly`–`Papers.arxiv_2603_17477.initMag3DNestedCos`:
  Section 4.2–4.3 1D and 3D unit-sphere initial magnetization profiles.
-/

@[expose] public section

namespace Papers.arxiv_2603_17477

open scoped InnerProductSpace ContDiff

/-! ### Part 1: Exact Non-Constant Damped LLG Spin-Wave Solution -/

section DampedSpinWave

private lemma add_sqrt_one_add_sq_pos (u : ℝ) : 0 < u + Real.sqrt (1 + u ^ 2) := by
  have hsq : u ^ 2 < Real.sqrt (1 + u ^ 2) ^ 2 := by
    rw [Real.sq_sqrt (by positivity)]; linarith
  linarith [(abs_lt_of_sq_lt_sq' hsq (Real.sqrt_nonneg _)).1]

/-- Exact smooth non-constant unit-norm 1D periodic spin-wave solution of the damped LLG
equation `m_t = -m × Δm - α m × (m × Δm)` on `ℝ`. -/
noncomputable def dampedSpinWaveMag1D (α x t : ℝ) : MagVec :=
  let κ : ℝ := 2 * Real.pi
  let u : ℝ := Real.exp (α * κ ^ 2 * t)
  let r : ℝ := Real.sqrt (1 + u ^ 2)
  let sinθ : ℝ := 1 / r
  let cosθ : ℝ := u / r
  let φ : ℝ := Real.log (u + r) / α
  let ψ : ℝ := κ * x + φ
  magVecOf (sinθ * Real.cos ψ) (sinθ * Real.sin ψ) cosθ

/-- Unfolds `dampedSpinWaveMag1D`. -/
theorem dampedSpinWaveMag1D_def (α x t : ℝ) :
    dampedSpinWaveMag1D α x t =
      let κ : ℝ := 2 * Real.pi
      let u : ℝ := Real.exp (α * κ ^ 2 * t)
      let r : ℝ := Real.sqrt (1 + u ^ 2)
      let sinθ : ℝ := 1 / r
      let cosθ : ℝ := u / r
      let φ : ℝ := Real.log (u + r) / α
      let ψ : ℝ := κ * x + φ
      magVecOf (sinθ * Real.cos ψ) (sinθ * Real.sin ψ) cosθ := rfl

/-- The 1D damped spin-wave solution lies on the unit sphere `‖m‖ = 1` everywhere. -/
theorem norm_dampedSpinWaveMag1D (α x t : ℝ) : ‖dampedSpinWaveMag1D α x t‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, dampedSpinWaveMag1D, norm_sq_magVecOf]
  set u := Real.exp (α * (2 * Real.pi) ^ 2 * t)
  set r := Real.sqrt (1 + u ^ 2)
  have hu1 : 0 < 1 + u ^ 2 := by positivity
  have hr2 : r ^ 2 = 1 + u ^ 2 := Real.sq_sqrt hu1.le
  calc (1 / r * Real.cos _) ^ 2 + (1 / r * Real.sin _) ^ 2 + (u / r) ^ 2
      = (1 / r) ^ 2 * (Real.cos _ ^ 2 + Real.sin _ ^ 2) + (u / r) ^ 2 := by ring
    _ = (1 + u ^ 2) / r ^ 2 := by rw [Real.cos_sq_add_sin_sq]; ring
    _ = 1 := by rw [hr2, div_self hu1.ne']

/-- Spatial `1`-periodicity of `dampedSpinWaveMag1D`. -/
theorem dampedSpinWaveMag1D_periodic (α x t : ℝ) :
    dampedSpinWaveMag1D α (x + 1) t = dampedSpinWaveMag1D α x t := by
  simp only [dampedSpinWaveMag1D]
  set φ := Real.log (Real.exp (α * (2 * Real.pi) ^ 2 * t) +
    Real.sqrt (1 + Real.exp (α * (2 * Real.pi) ^ 2 * t) ^ 2)) / α
  rw [show 2 * Real.pi * (x + 1) + φ = (2 * Real.pi * x + φ) + 2 * Real.pi by ring,
    Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- `dampedSpinWaveMag1D` is spatially non-constant at every time `t`. -/
theorem dampedSpinWaveMag1D_nonconstant (α t : ℝ) :
    dampedSpinWaveMag1D α 0 t ≠ dampedSpinWaveMag1D α (1 / 2) t := by
  intro h
  have h0 := congrArg (fun v : MagVec ↦ v 0) h
  have h1 := congrArg (fun v : MagVec ↦ v 1) h
  simp only [dampedSpinWaveMag1D, magVecOf_apply_zero, magVecOf_apply_one,
    mul_zero, zero_add] at h0 h1
  set r := Real.sqrt (1 + Real.exp (α * (2 * Real.pi) ^ 2 * t) ^ 2)
  set φ := Real.log (Real.exp (α * (2 * Real.pi) ^ 2 * t) + r) / α
  have hψ : 2 * Real.pi * (1 / 2 : ℝ) + φ = φ + Real.pi := by ring
  rw [hψ, Real.cos_add_pi] at h0
  rw [hψ, Real.sin_add_pi] at h1
  have hc : 1 / r * Real.cos φ = 0 := by linarith
  have hs : 1 / r * Real.sin φ = 0 := by linarith
  have hpos : 0 < (1 / r) ^ 2 := by positivity
  nlinarith [Real.cos_sq_add_sin_sq φ]

private lemma contDiff_dampedSpinWaveMag1D_space (α t : ℝ) :
    ContDiff ℝ 2 (fun y ↦ dampedSpinWaveMag1D α y t) := by
  have hψ : ContDiff ℝ 2 (fun y : ℝ ↦ 2 * Real.pi * y +
      Real.log (Real.exp (α * (2 * Real.pi) ^ 2 * t) +
        Real.sqrt (1 + Real.exp (α * (2 * Real.pi) ^ 2 * t) ^ 2)) / α) :=
    (contDiff_const.mul contDiff_id).add contDiff_const
  exact contDiff_magVecOf (contDiff_const.mul hψ.cos) (contDiff_const.mul hψ.sin) contDiff_const

private lemma iteratedDeriv_two_circle (a b κ φ x : ℝ) :
    iteratedDeriv 2 (fun y : ℝ ↦
      magVecOf (a * Real.cos (κ * y + φ)) (a * Real.sin (κ * y + φ)) b) x =
      magVecOf (-κ ^ 2 * (a * Real.cos (κ * x + φ)))
        (-κ ^ 2 * (a * Real.sin (κ * x + φ))) 0 := by
  have hψ : ∀ y : ℝ, HasDerivAt (fun z ↦ κ * z + φ) κ y := fun y ↦ by
    simpa using ((hasDerivAt_id y).const_mul κ).add_const φ
  have hd1 : ∀ y : ℝ, HasDerivAt (fun z : ℝ ↦
      magVecOf (a * Real.cos (κ * z + φ)) (a * Real.sin (κ * z + φ)) b)
      (magVecOf (-κ * a * Real.sin (κ * y + φ)) (κ * a * Real.cos (κ * y + φ)) 0) y := fun y ↦ by
    refine (hasDerivAt_magVecOf (((hψ y).cos).const_mul a) (((hψ y).sin).const_mul a)
      (hasDerivAt_const y b)).congr_deriv ?_
    ext i; fin_cases i <;> simp <;> ring
  have hd2 : HasDerivAt (deriv (fun z : ℝ ↦
      magVecOf (a * Real.cos (κ * z + φ)) (a * Real.sin (κ * z + φ)) b))
      (magVecOf (-κ ^ 2 * (a * Real.cos (κ * x + φ)))
        (-κ ^ 2 * (a * Real.sin (κ * x + φ))) 0) x := by
    rw [show deriv (fun z : ℝ ↦
        magVecOf (a * Real.cos (κ * z + φ)) (a * Real.sin (κ * z + φ)) b) = fun y ↦
        magVecOf (-κ * a * Real.sin (κ * y + φ)) (κ * a * Real.cos (κ * y + φ)) 0 from
      funext fun y ↦ (hd1 y).deriv]
    refine (hasDerivAt_magVecOf (((hψ x).sin).const_mul (-κ * a))
      (((hψ x).cos).const_mul (κ * a)) (hasDerivAt_const x (0 : ℝ))).congr_deriv ?_
    ext i; fin_cases i <;> simp <;> ring
  rw [iteratedDeriv_eq_iterate, Function.iterate_succ_apply', Function.iterate_one]
  exact hd2.deriv

/-- `dampedSpinWaveMag1D` satisfies `∂_t m = -m × ∂_x² m - α m × (m × ∂_x² m)` pointwise
everywhere for `α ≠ 0`. -/
theorem hasDerivAt_dampedSpinWaveMag1D {α : ℝ} (hα : α ≠ 0) (x t : ℝ) :
    HasDerivAt (fun s ↦ dampedSpinWaveMag1D α x s)
      (llgRHS α (fun y ↦ dampedSpinWaveMag1D α y t) x) t := by
  set κ := 2 * Real.pi
  set u := Real.exp (α * κ ^ 2 * t)
  set r := Real.sqrt (1 + u ^ 2)
  set φ := Real.log (u + r) / α
  have hu1 : 0 < 1 + u ^ 2 := by positivity
  have hr_ne : r ≠ 0 := (Real.sqrt_pos.mpr hu1).ne'
  have hr2 : r ^ 2 = 1 + u ^ 2 := Real.sq_sqrt hu1.le
  have hur_ne : u + r ≠ 0 := (add_sqrt_one_add_sq_pos u).ne'
  have hu_d : HasDerivAt (fun s ↦ Real.exp (α * κ ^ 2 * s)) (α * κ ^ 2 * u) t := by
    have hl : HasDerivAt (fun s ↦ α * κ ^ 2 * s) (α * κ ^ 2) t := by
      simpa using (hasDerivAt_id t).const_mul (α * κ ^ 2)
    exact hl.exp.congr_deriv (by ring)
  have hr_d : HasDerivAt (fun s ↦ Real.sqrt (1 + Real.exp (α * κ ^ 2 * s) ^ 2))
      (α * κ ^ 2 * u ^ 2 / r) t := by
    have h1u : HasDerivAt (fun s ↦ 1 + Real.exp (α * κ ^ 2 * s) ^ 2)
        (2 * α * κ ^ 2 * u ^ 2) t := ((hu_d.pow 2).const_add 1).congr_deriv (by ring)
    exact (h1u.sqrt hu1.ne').congr_deriv (by ring)
  have hsin_d : HasDerivAt (fun s ↦ 1 / Real.sqrt (1 + Real.exp (α * κ ^ 2 * s) ^ 2))
      (-α * κ ^ 2 * u ^ 2 / r ^ 3) t :=
    ((hasDerivAt_const t (1 : ℝ)).div hr_d hr_ne).congr_deriv (by ring)
  have hcos_d : HasDerivAt
      (fun s ↦ Real.exp (α * κ ^ 2 * s) / Real.sqrt (1 + Real.exp (α * κ ^ 2 * s) ^ 2))
      (α * κ ^ 2 * u / r ^ 3) t := by
    refine (hu_d.div hr_d hr_ne).congr_deriv ?_
    calc ((α * κ ^ 2 * u) * r - u * (α * κ ^ 2 * u ^ 2 / r)) / r ^ 2
        = α * κ ^ 2 * u * (r ^ 2 - u ^ 2) / r ^ 3 := by field_simp [hr_ne]
      _ = α * κ ^ 2 * u / r ^ 3 := by rw [hr2]; ring
  have hψ_d : HasDerivAt (fun s ↦ κ * x + Real.log (Real.exp (α * κ ^ 2 * s) +
      Real.sqrt (1 + Real.exp (α * κ ^ 2 * s) ^ 2)) / α) (κ ^ 2 * (u / r)) t := by
    refine (((hu_d.add hr_d).log hur_ne).div_const α).const_add (κ * x) |>.congr_deriv ?_
    simp only [Pi.add_apply]
    field_simp [hα, hr_ne, hur_ne]; ring
  refine (hasDerivAt_magVecOf (hsin_d.mul hψ_d.cos) (hsin_d.mul hψ_d.sin) hcos_d).congr_deriv ?_
  rw [llgRHS_def, InnerProductSpace.laplacian_eq_iteratedDeriv_real]
  rw [show (fun y ↦ dampedSpinWaveMag1D α y t) = fun y ↦
      magVecOf ((1 / r) * Real.cos (κ * y + φ)) ((1 / r) * Real.sin (κ * y + φ)) (u / r) from rfl,
    iteratedDeriv_two_circle]
  ext i; fin_cases i
  · simp [dampedSpinWaveMag1D]; ring
  · simp [dampedSpinWaveMag1D]; ring
  · simp only [neg_mul, one_div, mul_neg, Fin.reduceFinMk, magVecOf_apply_two, dampedSpinWaveMag1D,
      PiLp.sub_apply, Fin.isValue, PiLp.neg_apply, magCross_apply_two, magVecOf_apply_zero,
      magVecOf_apply_one, sub_neg_eq_add, neg_add_rev, neg_neg, PiLp.smul_apply,
      magCross_apply_one, mul_zero, sub_zero, magCross_apply_zero, zero_add, smul_eq_mul,
      κ, u, r, φ]
    have h2 := Real.cos_sq_add_sin_sq (2 * Real.pi * x + Real.log
      (Real.exp (α * (2 * Real.pi) ^ 2 * t) +
        Real.sqrt (1 + Real.exp (α * (2 * Real.pi) ^ 2 * t) ^ 2)) / α)
    linear_combination -(α * (2 * Real.pi) ^ 2 * Real.exp (α * (2 * Real.pi) ^ 2 * t) /
      Real.sqrt (1 + Real.exp (α * (2 * Real.pi) ^ 2 * t) ^ 2) ^ 3) * h2

/-- `dampedSpinWaveMag1D` is a global classical solution of the damped LLG equation on `ℝ`
for `α > 0`. -/
theorem isLLGSolutionOn_dampedSpinWaveMag1D {α : ℝ} (hα : 0 < α) :
    IsLLGSolutionOn α Set.univ (dampedSpinWaveMag1D α) := fun x _ t ↦
  hasDerivAt_dampedSpinWaveMag1D hα.ne' x t

/-- Lift of `dampedSpinWaveMag1D` to `EuclideanSpace ℝ (Fin 1) × ℝ` for box energy dissipation. -/
noncomputable def dampedSpinWaveMagBox1D (α : ℝ) (p : EuclideanSpace ℝ (Fin 1) × ℝ) : MagVec :=
  dampedSpinWaveMag1D α (p.1 0) p.2

/-- Unfolds `dampedSpinWaveMagBox1D`. -/
theorem dampedSpinWaveMagBox1D_def (α : ℝ) (p : EuclideanSpace ℝ (Fin 1) × ℝ) :
    dampedSpinWaveMagBox1D α p = dampedSpinWaveMag1D α (p.1 0) p.2 := rfl

/-- Smoothness (`C³`) of `dampedSpinWaveMagBox1D α`. -/
theorem contDiff_dampedSpinWaveMagBox1D (α : ℝ) :
    ContDiff ℝ 3 (dampedSpinWaveMagBox1D α) := by
  have hproj : ContDiff ℝ ⊤ (fun p : EuclideanSpace ℝ (Fin 1) × ℝ ↦ (p.1 0 : ℝ)) :=
    (contDiff_piLp_apply 2 (i := (0 : Fin 1))).comp contDiff_fst
  have hu : ContDiff ℝ ⊤ (fun p : EuclideanSpace ℝ (Fin 1) × ℝ ↦
      Real.exp (α * (2 * Real.pi) ^ 2 * p.2)) :=
    (contDiff_const.mul contDiff_snd).exp
  have hr : ContDiff ℝ ⊤ (fun p : EuclideanSpace ℝ (Fin 1) × ℝ ↦
      Real.sqrt (1 + Real.exp (α * (2 * Real.pi) ^ 2 * p.2) ^ 2)) :=
    (contDiff_const.add (hu.pow 2)).sqrt fun p ↦ by positivity
  have hr_ne : ∀ p : EuclideanSpace ℝ (Fin 1) × ℝ,
      Real.sqrt (1 + Real.exp (α * (2 * Real.pi) ^ 2 * p.2) ^ 2) ≠ 0 :=
    fun p ↦ (Real.sqrt_pos.mpr (by positivity)).ne'
  have hsinθ : ContDiff ℝ ⊤ (fun p : EuclideanSpace ℝ (Fin 1) × ℝ ↦
      1 / Real.sqrt (1 + Real.exp (α * (2 * Real.pi) ^ 2 * p.2) ^ 2)) :=
    contDiff_const.div hr hr_ne
  have hcosθ := hu.div hr hr_ne
  have hφ : ContDiff ℝ ⊤ (fun p : EuclideanSpace ℝ (Fin 1) × ℝ ↦
      Real.log (Real.exp (α * (2 * Real.pi) ^ 2 * p.2) +
        Real.sqrt (1 + Real.exp (α * (2 * Real.pi) ^ 2 * p.2) ^ 2)) / α) :=
    ((hu.add hr).log fun p ↦ (add_sqrt_one_add_sq_pos _).ne').div_const α
  have hψ : ContDiff ℝ ⊤ (fun p : EuclideanSpace ℝ (Fin 1) × ℝ ↦ 2 * Real.pi * p.1 0 +
      Real.log (Real.exp (α * (2 * Real.pi) ^ 2 * p.2) +
        Real.sqrt (1 + Real.exp (α * (2 * Real.pi) ^ 2 * p.2) ^ 2)) / α) :=
    (contDiff_const.mul hproj).add hφ
  exact (contDiff_magVecOf (hsinθ.mul hψ.cos) (hsinθ.mul hψ.sin) hcosθ).of_le (by norm_num)

private lemma laplacian_euclid1_comp {g : ℝ → MagVec} (hg : ContDiff ℝ 2 g)
    (x : EuclideanSpace ℝ (Fin 1)) :
    Laplacian.laplacian (fun z : EuclideanSpace ℝ (Fin 1) ↦ g (z 0)) x =
      iteratedDeriv 2 g (x 0) := by
  have h1 := congrFun
    (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis
      (fun z : EuclideanSpace ℝ (Fin 1) ↦ g (z 0)) (EuclideanSpace.basisFun (Fin 1) ℝ)) x
  rw [h1, Fin.sum_univ_one]
  simp only [EuclideanSpace.basisFun_apply, iteratedFDeriv_two_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  have hg1 : Differentiable ℝ g := hg.differentiable (by norm_num)
  have hg2 : Differentiable ℝ (deriv g) :=
    (contDiff_succ_iff_deriv.mp hg).2.2.differentiable one_ne_zero
  have hfd2 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 1) ↦
      fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 1) ↦ g (y 0)) z)
      (fderiv ℝ (fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 1) ↦ g (y 0))) x) x :=
    (((hg.comp (contDiff_piLp_apply 2)).fderiv_right (m := 1) (by norm_num)).differentiable
      one_ne_zero x).hasFDerivAt
  have heval : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 1) ↦
      fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 1) ↦ g (y 0)) z (EuclideanSpace.single 0 1))
      ((ContinuousLinearMap.apply ℝ MagVec (EuclideanSpace.single 0 1)).comp
        (fderiv ℝ (fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 1) ↦ g (y 0))) x)) x := by
    simpa [Function.comp_def] using
      (ContinuousLinearMap.apply ℝ MagVec (EuclideanSpace.single 0 1)).hasFDerivAt.comp x hfd2
  have hderiv2 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 1) ↦ deriv g (z 0))
      ((ContinuousLinearMap.toSpanSingleton ℝ (deriv (deriv g) (x 0))).comp
        (PiLp.proj 2 (fun _ : Fin 1 ↦ ℝ) 0)) x := by
    simpa [Function.comp_def] using
      (hg2 (x 0)).hasDerivAt.hasFDerivAt.comp x (PiLp.hasFDerivAt_apply 2 x 0)
  rw [show (fun z : EuclideanSpace ℝ (Fin 1) ↦
      fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 1) ↦ g (y 0)) z (EuclideanSpace.single 0 1)) =
      fun z ↦ deriv g (z 0) from funext (fderiv_euclid1_coord0 hg1)] at heval
  have h0 := DFunLike.congr_fun (heval.unique hderiv2) (EuclideanSpace.single 0 1)
  simpa [iteratedDeriv_eq_iterate, PiLp.single_apply,
    ContinuousLinearMap.toSpanSingleton_apply_map_one] using h0

/-- `dampedSpinWaveMagBox1D α` solves the damped LLG equation globally on
`EuclideanSpace ℝ (Fin 1)` for `α > 0`. -/
theorem isLLGSolutionOn_dampedSpinWaveMagBox1D {α : ℝ} (hα : 0 < α) :
    IsLLGSolutionOn α Set.univ (fun x t ↦ dampedSpinWaveMagBox1D α (x, t)) := fun x _ t ↦ by
  change HasDerivAt (fun s ↦ dampedSpinWaveMag1D α (x 0) s)
    (llgRHS α (fun y : EuclideanSpace ℝ (Fin 1) ↦ dampedSpinWaveMag1D α (y 0) t) x) t
  rw [llgRHS_def, laplacian_euclid1_comp (contDiff_dampedSpinWaveMag1D_space α t) x]
  have h1d := hasDerivAt_dampedSpinWaveMag1D hα.ne' (x 0) t
  rwa [llgRHS_def, InnerProductSpace.laplacian_eq_iteratedDeriv_real] at h1d

/-- `dampedSpinWaveMagBox1D α` satisfies periodic value and flux boundary conditions on
`[0, 1]`. -/
theorem satisfiesPeriodicFluxBox_dampedSpinWaveMagBox1D (α t : ℝ) :
    SatisfiesPeriodicFluxBox unitIntervalBox1D (fun x ↦ dampedSpinWaveMagBox1D α (x, t)) := by
  intro i y _
  obtain rfl : i = 0 := Fin.eq_zero i
  have hup : (WithLp.toLp 2 ((0 : Fin 1).insertNth (α := fun _ ↦ ℝ)
      (unitIntervalBox1D.upper 0) y)) 0 = 1 := by rw [unitIntervalBox1D_def]; simp
  have hlo : (WithLp.toLp 2 ((0 : Fin 1).insertNth (α := fun _ ↦ ℝ)
      (unitIntervalBox1D.lower 0) y)) 0 = 0 := by rw [unitIntervalBox1D_def]; simp
  refine ⟨?_, ?_⟩
  · change dampedSpinWaveMag1D α _ t = dampedSpinWaveMag1D α _ t
    rw [hup, hlo]
    simpa using dampedSpinWaveMag1D_periodic α 0 t
  · have hg : Differentiable ℝ (fun r ↦ dampedSpinWaveMag1D α r t) :=
      (contDiff_dampedSpinWaveMag1D_space α t).differentiable (by norm_num)
    change fderiv ℝ (fun w : EuclideanSpace ℝ (Fin 1) ↦ dampedSpinWaveMag1D α (w 0) t) _ _ =
      fderiv ℝ (fun w : EuclideanSpace ℝ (Fin 1) ↦ dampedSpinWaveMag1D α (w 0) t) _ _
    rw [fderiv_euclid1_coord0 hg, fderiv_euclid1_coord0 hg, hup, hlo]
    have h0 : deriv (fun r ↦ dampedSpinWaveMag1D α (r + 1) t) 0 =
        deriv (fun r ↦ dampedSpinWaveMag1D α r t) 0 := by
      simp_rw [dampedSpinWaveMag1D_periodic]
    rwa [deriv_comp_add_const (fun r ↦ dampedSpinWaveMag1D α r t) 1 0, zero_add] at h0

/-- Monotone dissipation of Dirichlet energy along `dampedSpinWaveMagBox1D α` for `α > 0`. -/
theorem antitone_dirichletEnergyBox_dampedSpinWaveMagBox1D {α : ℝ} (hα : 0 < α) :
    Antitone (fun t ↦ dirichletEnergyBox unitIntervalBox1D
      (fun x ↦ dampedSpinWaveMagBox1D α (x, t))) :=
  antitone_dirichletEnergyBox_llg_periodic unitIntervalBox1D hα.le
    (contDiff_dampedSpinWaveMagBox1D α)
    (fun x _ t ↦ isLLGSolutionOn_dampedSpinWaveMagBox1D hα x trivial t)
    (satisfiesPeriodicFluxBox_dampedSpinWaveMagBox1D α)

end DampedSpinWave

/-! ### Part 2: Section 4.1 1D and 3D Exact Benchmarks & Section 4.2–4.3 Initial Profiles -/

section BenchmarksAndProfiles

/-- Fourth-degree boundary-vanishing factor `s^2 (1 - s)^2`. -/
def polyFactor (s : ℝ) : ℝ := s ^ 2 * (1 - s) ^ 2

/-- Unfolds `polyFactor`. -/
theorem polyFactor_def (s : ℝ) : polyFactor s = s ^ 2 * (1 - s) ^ 2 := rfl

private lemma hasDerivAt_polyFactor (s : ℝ) :
    HasDerivAt polyFactor (2 * s * (1 - s) ^ 2 + s ^ 2 * (2 * (1 - s) * (-1))) s := by
  have h1 : HasDerivAt (fun r : ℝ ↦ r ^ 2) (2 * s) s := by
    simpa using (hasDerivAt_id s).fun_pow 2
  have h2 : HasDerivAt (fun r : ℝ ↦ (1 - r) ^ 2) (2 * (1 - s) * (-1)) s := by
    have hl : HasDerivAt (fun r : ℝ ↦ 1 - r) (-1) s := by
      simpa using (hasDerivAt_const s (1 : ℝ)).fun_sub (hasDerivAt_id s)
    simpa using hl.fun_pow 2
  change HasDerivAt (fun r ↦ r ^ 2 * (1 - r) ^ 2) _ s
  convert h1.fun_mul h2

private lemma deriv_polyFactor_zero : deriv polyFactor 0 = 0 := by
  simpa using (hasDerivAt_polyFactor 0).deriv

private lemma deriv_polyFactor_one : deriv polyFactor 1 = 0 := by
  simpa using (hasDerivAt_polyFactor 1).deriv

private lemma contDiff_polyFactor : ContDiff ℝ ⊤ polyFactor :=
  (contDiff_id.pow 2).mul ((contDiff_const.sub contDiff_id).pow 2)

/-- 1D analytical exact magnetization benchmark `m_e(x, t)` with homogeneous Neumann boundary
conditions on `[0, 1]`. -/
noncomputable def exactMag1D (x t : ℝ) : MagVec :=
  magVecOf (Real.cos (Real.cos (Real.pi * x)) * Real.sin t)
    (Real.sin (Real.cos (Real.pi * x)) * Real.sin t) (Real.cos t)

/-- Unfolds `exactMag1D`. -/
theorem exactMag1D_def (x t : ℝ) :
    exactMag1D x t = magVecOf (Real.cos (Real.cos (Real.pi * x)) * Real.sin t)
      (Real.sin (Real.cos (Real.pi * x)) * Real.sin t) (Real.cos t) := rfl

/-- Unit-sphere norm of the 1D exact benchmark solution. -/
theorem norm_exactMag1D (x t : ℝ) : ‖exactMag1D x t‖ = 1 :=
  norm_magVecOf_spherical (Real.cos (Real.pi * x)) t

/-- Homogeneous Neumann boundary conditions `∂_x m_e(0, t) = ∂_x m_e(1, t) = 0` for `exactMag1D`. -/
theorem deriv_exactMag1D_neumann (t : ℝ) :
    deriv (fun x ↦ exactMag1D x t) 0 = 0 ∧ deriv (fun x ↦ exactMag1D x t) 1 = 0 := by
  have hg : Differentiable ℝ (fun θ : ℝ ↦
      magVecOf (Real.cos θ * Real.sin t) (Real.sin θ * Real.sin t) (Real.cos t)) :=
    (contDiff_spherical_angle t).differentiable (by norm_num)
  have hθd : ∀ x, HasDerivAt (fun y ↦ Real.cos (Real.pi * y))
      (-Real.sin (Real.pi * x) * Real.pi) x := fun x ↦ by
    have hl : HasDerivAt (fun y : ℝ ↦ Real.pi * y) Real.pi x := by
      simpa using (hasDerivAt_id x).const_mul Real.pi
    exact hl.cos
  refine ⟨?_, ?_⟩
  · refine deriv_comp_real_eq_zero (hθd 0).differentiableAt (hg _) ?_
    rw [(hθd 0).deriv]; simp
  · refine deriv_comp_real_eq_zero (hθd 1).differentiableAt (hg _) ?_
    rw [(hθd 1).deriv]; simp

/-- Lift of `exactMag1D` to `EuclideanSpace ℝ (Fin 1) × ℝ`. -/
noncomputable def exactMagBox1D (p : EuclideanSpace ℝ (Fin 1) × ℝ) : MagVec :=
  exactMag1D (p.1 0) p.2

/-- Unfolds `exactMagBox1D`. -/
theorem exactMagBox1D_def (p : EuclideanSpace ℝ (Fin 1) × ℝ) :
    exactMagBox1D p = exactMag1D (p.1 0) p.2 := rfl

/-- Homogeneous Neumann boundary condition on `unitIntervalBox1D` for `exactMagBox1D`. -/
theorem satisfiesHomogeneousNeumannBox_exactMagBox1D (t : ℝ) :
    SatisfiesHomogeneousNeumannBox unitIntervalBox1D (fun x ↦ exactMagBox1D (x, t)) := by
  intro i y _
  obtain rfl : i = 0 := Fin.eq_zero i
  have hg : Differentiable ℝ (fun r ↦ exactMag1D r t) :=
    (contDiff_magVecOf (k := 1)
      ((Real.contDiff_cos.comp (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))).mul
        contDiff_const)
      ((Real.contDiff_sin.comp (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))).mul
        contDiff_const)
      contDiff_const).differentiable one_ne_zero
  have hup : (WithLp.toLp 2 ((0 : Fin 1).insertNth (α := fun _ ↦ ℝ)
      (unitIntervalBox1D.upper 0) y)) 0 = 1 := by rw [unitIntervalBox1D_def]; simp
  have hlo : (WithLp.toLp 2 ((0 : Fin 1).insertNth (α := fun _ ↦ ℝ)
      (unitIntervalBox1D.lower 0) y)) 0 = 0 := by rw [unitIntervalBox1D_def]; simp
  change fderiv ℝ (fun w : EuclideanSpace ℝ (Fin 1) ↦ exactMag1D (w 0) t) _ _ = 0 ∧
    fderiv ℝ (fun w : EuclideanSpace ℝ (Fin 1) ↦ exactMag1D (w 0) t) _ _ = 0
  rw [fderiv_euclid1_coord0 hg, fderiv_euclid1_coord0 hg, hup, hlo]
  exact ⟨(deriv_exactMag1D_neumann t).2, (deriv_exactMag1D_neumann t).1⟩

/-- Exact forcing source term `f_e = ∂_t m_e - llgRHS α m_e` for the 1D benchmark `exactMag1D`. -/
noncomputable def exactForcing1D (α x t : ℝ) : MagVec :=
  deriv (fun s ↦ exactMag1D x s) t - llgRHS α (fun y ↦ exactMag1D y t) x

/-- Unfolds `exactForcing1D`. -/
theorem exactForcing1D_def (α x t : ℝ) :
    exactForcing1D α x t =
      deriv (fun s ↦ exactMag1D x s) t - llgRHS α (fun y ↦ exactMag1D y t) x := rfl

/-- `exactMag1D` satisfies the forced continuous LLG equation with source `exactForcing1D α` for
every damping parameter `α`. -/
theorem isForcedLLGSolutionOn_exactMag1D (α : ℝ) :
    IsForcedLLGSolutionOn α Set.univ (exactForcing1D α) exactMag1D := fun x _ t ↦ by
  have h1 := ((Real.hasDerivAt_sin t).const_mul (Real.cos (Real.cos (Real.pi * x))))
  have h2 := ((Real.hasDerivAt_sin t).const_mul (Real.sin (Real.cos (Real.pi * x))))
  have hdt := hasDerivAt_magVecOf h1 h2 (Real.hasDerivAt_cos t)
  have heq : llgRHS α (fun y ↦ exactMag1D y t) x + exactForcing1D α x t =
      magVecOf (Real.cos (Real.cos (Real.pi * x)) * Real.cos t)
        (Real.sin (Real.cos (Real.pi * x)) * Real.cos t) (-Real.sin t) := by
    rw [exactForcing1D, add_sub_cancel]; exact hdt.deriv
  rw [heq]; exact hdt

/-- 3D analytical exact magnetization benchmark `m_e(x, t)` on `EuclideanSpace ℝ (Fin 3)` with
homogeneous Neumann boundary conditions on `[0, 1]³`. -/
noncomputable def exactMag3D (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) : MagVec :=
  magVecOf (Real.cos (polyFactor (x 0) * polyFactor (x 1) * polyFactor (x 2)) * Real.sin t)
    (Real.sin (polyFactor (x 0) * polyFactor (x 1) * polyFactor (x 2)) * Real.sin t) (Real.cos t)

/-- Unfolds `exactMag3D`. -/
theorem exactMag3D_def (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    exactMag3D x t = magVecOf
      (Real.cos (polyFactor (x 0) * polyFactor (x 1) * polyFactor (x 2)) * Real.sin t)
      (Real.sin (polyFactor (x 0) * polyFactor (x 1) * polyFactor (x 2)) * Real.sin t)
      (Real.cos t) := rfl

/-- Unit-sphere norm of the 3D exact benchmark solution. -/
theorem norm_exactMag3D (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) : ‖exactMag3D x t‖ = 1 :=
  norm_magVecOf_spherical (polyFactor (x 0) * polyFactor (x 1) * polyFactor (x 2)) t

private lemma polyFactor_product_diff :
    Differentiable ℝ (fun z : EuclideanSpace ℝ (Fin 3) ↦
      polyFactor (z 0) * polyFactor (z 1) * polyFactor (z 2)) :=
  ((contDiff_polyFactor.comp (contDiff_piLp_apply 2 (i := (0 : Fin 3))) |>.mul
    (contDiff_polyFactor.comp (contDiff_piLp_apply 2 (i := (1 : Fin 3))))).mul
    (contDiff_polyFactor.comp (contDiff_piLp_apply 2 (i := (2 : Fin 3))))).differentiable
    (by norm_num)

private lemma fderiv_polyFactor_product_eq_zero {x : EuclideanSpace ℝ (Fin 3)} {i : Fin 3}
    (hbd : x i = 0 ∨ x i = 1) :
    fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 3) ↦
        polyFactor (z 0) * polyFactor (z 1) * polyFactor (z 2)) x
      (EuclideanSpace.single i 1) = 0 := by
  have hdiff : Differentiable ℝ polyFactor := contDiff_polyFactor.differentiable (by norm_num)
  have hcomp : ∀ j : Fin 3, HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 3) ↦ polyFactor (z j))
      ((ContinuousLinearMap.toSpanSingleton ℝ (deriv polyFactor (x j))).comp
        (PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) j)) x := fun j ↦ by
    simpa [Function.comp_def] using
      (hdiff (x j)).hasDerivAt.hasFDerivAt.comp x (PiLp.hasFDerivAt_apply 2 x j)
  have hprod := ((hcomp 0).fun_mul (hcomp 1)).fun_mul (hcomp 2)
  rw [hprod.fderiv]
  have hzero : ∀ k : Fin 3, x k = 0 ∨ x k = 1 → deriv polyFactor (x k) = 0 := by
    rintro k (h0 | h1)
    · simp [h0, deriv_polyFactor_zero]
    · simp [h1, deriv_polyFactor_one]
  fin_cases i <;> dsimp at hbd <;>
    simp [PiLp.proj_apply, ContinuousLinearMap.toSpanSingleton_apply, hzero _ hbd]

/-- Homogeneous Neumann boundary condition on `[0, 1]³` (`unitCubeBox3D`) for `exactMag3D`. -/
theorem satisfiesHomogeneousNeumannBox_exactMag3D (t : ℝ) :
    SatisfiesHomogeneousNeumannBox unitCubeBox3D (fun x ↦ exactMag3D x t) := by
  have hg : Differentiable ℝ (fun θ : ℝ ↦
      magVecOf (Real.cos θ * Real.sin t) (Real.sin θ * Real.sin t) (Real.cos t)) :=
    (contDiff_spherical_angle t).differentiable (by norm_num)
  intro i y _
  exact ⟨fderiv_comp_euclid_eq_zero (polyFactor_product_diff _) (hg _)
      (fderiv_polyFactor_product_eq_zero (Or.inr (by rw [unitCubeBox3D_def]; simp))),
    fderiv_comp_euclid_eq_zero (polyFactor_product_diff _) (hg _)
      (fderiv_polyFactor_product_eq_zero (Or.inl (by rw [unitCubeBox3D_def]; simp)))⟩

/-- Exact forcing source term `f_e = ∂_t m_e - llgRHS α m_e` for the 3D benchmark `exactMag3D`. -/
noncomputable def exactForcing3D (α : ℝ) (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) : MagVec :=
  deriv (fun s ↦ exactMag3D x s) t - llgRHS α (fun y ↦ exactMag3D y t) x

/-- Unfolds `exactForcing3D`. -/
theorem exactForcing3D_def (α : ℝ) (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    exactForcing3D α x t =
      deriv (fun s ↦ exactMag3D x s) t - llgRHS α (fun y ↦ exactMag3D y t) x := rfl

/-- `exactMag3D` satisfies the forced continuous LLG equation with source `exactForcing3D α` for
every damping parameter `α`. -/
theorem isForcedLLGSolutionOn_exactMag3D (α : ℝ) :
    IsForcedLLGSolutionOn α Set.univ (exactForcing3D α) exactMag3D := fun x _ t ↦ by
  let θ := polyFactor (x 0) * polyFactor (x 1) * polyFactor (x 2)
  have hdt := hasDerivAt_magVecOf ((Real.hasDerivAt_sin t).const_mul (Real.cos θ))
    ((Real.hasDerivAt_sin t).const_mul (Real.sin θ)) (Real.hasDerivAt_cos t)
  have heq : llgRHS α (fun y ↦ exactMag3D y t) x + exactForcing3D α x t =
      magVecOf (Real.cos θ * Real.cos t) (Real.sin θ * Real.cos t) (-Real.sin t) := by
    rw [exactForcing3D, add_sub_cancel]; exact hdt.deriv
  rw [heq]; exact hdt

/-- 1D polynomial initial magnetization profile
`(cos(x^2(1-x)^2) sin(0.01), sin(x^2(1-x)^2) sin(0.01), cos(0.01))`. -/
noncomputable def initMag1DPoly (x : ℝ) : MagVec :=
  magVecOf (Real.cos (polyFactor x) * Real.sin (0.01 : ℝ))
    (Real.sin (polyFactor x) * Real.sin (0.01 : ℝ)) (Real.cos (0.01 : ℝ))

/-- Unfolds `initMag1DPoly`. -/
theorem initMag1DPoly_def (x : ℝ) :
    initMag1DPoly x = magVecOf (Real.cos (polyFactor x) * Real.sin (0.01 : ℝ))
      (Real.sin (polyFactor x) * Real.sin (0.01 : ℝ)) (Real.cos (0.01 : ℝ)) := rfl

/-- Unit-sphere norm of `initMag1DPoly`. -/
theorem norm_initMag1DPoly (x : ℝ) : ‖initMag1DPoly x‖ = 1 :=
  norm_magVecOf_spherical (polyFactor x) (0.01 : ℝ)

/-- Homogeneous Neumann boundary conditions `∂_x m_0(0) = ∂_x m_0(1) = 0` for `initMag1DPoly`. -/
theorem deriv_initMag1DPoly_neumann :
    deriv initMag1DPoly 0 = 0 ∧ deriv initMag1DPoly 1 = 0 := by
  let g : ℝ → MagVec := fun θ ↦
    magVecOf (Real.cos θ * Real.sin (0.01 : ℝ)) (Real.sin θ * Real.sin (0.01 : ℝ))
      (Real.cos (0.01 : ℝ))
  have hg : Differentiable ℝ g :=
    (contDiff_spherical_angle (0.01 : ℝ)).differentiable (by norm_num)
  have hθ : Differentiable ℝ polyFactor := contDiff_polyFactor.differentiable (by norm_num)
  change deriv (fun y ↦ g (polyFactor y)) 0 = 0 ∧ deriv (fun y ↦ g (polyFactor y)) 1 = 0
  exact ⟨deriv_comp_real_eq_zero (hθ 0) (hg _) deriv_polyFactor_zero,
    deriv_comp_real_eq_zero (hθ 1) (hg _) deriv_polyFactor_one⟩

/-- 1D cosine initial magnetization profile
`(cos(cos(π x)) sin(0.01), sin(cos(π x)) sin(0.01), cos(0.01))`. -/
noncomputable def initMag1DCos (x : ℝ) : MagVec :=
  magVecOf (Real.cos (Real.cos (Real.pi * x)) * Real.sin (0.01 : ℝ))
    (Real.sin (Real.cos (Real.pi * x)) * Real.sin (0.01 : ℝ)) (Real.cos (0.01 : ℝ))

/-- Unfolds `initMag1DCos`. -/
theorem initMag1DCos_def (x : ℝ) :
    initMag1DCos x = magVecOf (Real.cos (Real.cos (Real.pi * x)) * Real.sin (0.01 : ℝ))
      (Real.sin (Real.cos (Real.pi * x)) * Real.sin (0.01 : ℝ)) (Real.cos (0.01 : ℝ)) := rfl

/-- Unit-sphere norm of `initMag1DCos`. -/
theorem norm_initMag1DCos (x : ℝ) : ‖initMag1DCos x‖ = 1 :=
  norm_magVecOf_spherical (Real.cos (Real.pi * x)) (0.01 : ℝ)

/-- Homogeneous Neumann boundary conditions `∂_x m_0(0) = ∂_x m_0(1) = 0` for `initMag1DCos`. -/
theorem deriv_initMag1DCos_neumann : deriv initMag1DCos 0 = 0 ∧ deriv initMag1DCos 1 = 0 :=
  deriv_exactMag1D_neumann (0.01 : ℝ)

/-- 3D product-polynomial initial magnetization profile
`(cos(XYZ) sin(0.01), sin(XYZ) sin(0.01), cos(0.01))` where `X = x^2(1-x)^2`, etc. -/
noncomputable def initMag3DPoly (x : EuclideanSpace ℝ (Fin 3)) : MagVec :=
  magVecOf (Real.cos (polyFactor (x 0) * polyFactor (x 1) * polyFactor (x 2)) * Real.sin (0.01 : ℝ))
    (Real.sin (polyFactor (x 0) * polyFactor (x 1) * polyFactor (x 2)) * Real.sin (0.01 : ℝ))
    (Real.cos (0.01 : ℝ))

/-- Unfolds `initMag3DPoly`. -/
theorem initMag3DPoly_def (x : EuclideanSpace ℝ (Fin 3)) :
    initMag3DPoly x = magVecOf
      (Real.cos (polyFactor (x 0) * polyFactor (x 1) * polyFactor (x 2)) * Real.sin (0.01 : ℝ))
      (Real.sin (polyFactor (x 0) * polyFactor (x 1) * polyFactor (x 2)) * Real.sin (0.01 : ℝ))
      (Real.cos (0.01 : ℝ)) := rfl

/-- Unit-sphere norm of `initMag3DPoly`. -/
theorem norm_initMag3DPoly (x : EuclideanSpace ℝ (Fin 3)) : ‖initMag3DPoly x‖ = 1 :=
  norm_magVecOf_spherical (polyFactor (x 0) * polyFactor (x 1) * polyFactor (x 2)) (0.01 : ℝ)

/-- Homogeneous Neumann boundary condition on `[0, 1]³` for `initMag3DPoly`. -/
theorem satisfiesHomogeneousNeumannBox_initMag3DPoly :
    SatisfiesHomogeneousNeumannBox unitCubeBox3D initMag3DPoly :=
  satisfiesHomogeneousNeumannBox_exactMag3D (0.01 : ℝ)

private lemma satisfiesHomogeneousNeumannBox_coord0 {θ : ℝ → ℝ} {g : ℝ → MagVec}
    (hθ : Differentiable ℝ θ) (hg : Differentiable ℝ g)
    (h0 : deriv θ 0 = 0) (h1 : deriv θ 1 = 0) :
    SatisfiesHomogeneousNeumannBox unitCubeBox3D (fun z ↦ g (θ (z 0))) := by
  have hproj : Differentiable ℝ (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 0) :=
    (PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) 0).differentiable
  have hθ_comp : Differentiable ℝ (fun z : EuclideanSpace ℝ (Fin 3) ↦ θ (z 0)) := fun z ↦
    (hθ (z 0)).comp z (hproj z)
  have hθ_zero : ∀ {x : EuclideanSpace ℝ (Fin 3)} {i : Fin 3}, (i = 0 → x 0 = 0 ∨ x 0 = 1) →
      fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 3) ↦ θ (z 0)) x (EuclideanSpace.single i 1) = 0 := by
    intro x i hx
    have hfd : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 3) ↦ θ (z 0))
        ((ContinuousLinearMap.toSpanSingleton ℝ (deriv θ (x 0))).comp
          (PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) 0)) x := by
      simpa [Function.comp_def] using
        (hθ (x 0)).hasDerivAt.hasFDerivAt.comp x (PiLp.hasFDerivAt_apply 2 x 0)
    rw [hfd.fderiv]
    fin_cases i
    · rcases hx rfl with h0' | h1'
      · simp [h0', h0]
      · simp [h1', h1]
    · simp
    · simp
  intro i y _
  refine ⟨?_, ?_⟩
  · refine fderiv_comp_euclid_eq_zero (hθ_comp _) (hg _) (hθ_zero fun hi ↦ Or.inr ?_)
    subst hi; rw [unitCubeBox3D_def]; simp
  · refine fderiv_comp_euclid_eq_zero (hθ_comp _) (hg _) (hθ_zero fun hi ↦ Or.inl ?_)
    subst hi; rw [unitCubeBox3D_def]; simp

/-- 3D single-coordinate polynomial initial magnetization profile
`(cos(x₀^2(1-x₀)^2) sin(0.01), sin(x₀^2(1-x₀)^2) sin(0.01), cos(0.01))`. -/
noncomputable def initMag3DPolyX (x : EuclideanSpace ℝ (Fin 3)) : MagVec :=
  magVecOf (Real.cos (polyFactor (x 0)) * Real.sin (0.01 : ℝ))
    (Real.sin (polyFactor (x 0)) * Real.sin (0.01 : ℝ)) (Real.cos (0.01 : ℝ))

/-- Unfolds `initMag3DPolyX`. -/
theorem initMag3DPolyX_def (x : EuclideanSpace ℝ (Fin 3)) :
    initMag3DPolyX x = magVecOf (Real.cos (polyFactor (x 0)) * Real.sin (0.01 : ℝ))
      (Real.sin (polyFactor (x 0)) * Real.sin (0.01 : ℝ)) (Real.cos (0.01 : ℝ)) := rfl

/-- Unit-sphere norm of `initMag3DPolyX`. -/
theorem norm_initMag3DPolyX (x : EuclideanSpace ℝ (Fin 3)) : ‖initMag3DPolyX x‖ = 1 :=
  norm_magVecOf_spherical (polyFactor (x 0)) (0.01 : ℝ)

/-- Homogeneous Neumann boundary condition on `[0, 1]³` for `initMag3DPolyX`. -/
theorem satisfiesHomogeneousNeumannBox_initMag3DPolyX :
    SatisfiesHomogeneousNeumannBox unitCubeBox3D initMag3DPolyX :=
  satisfiesHomogeneousNeumannBox_coord0 (contDiff_polyFactor.differentiable (by norm_num))
    ((contDiff_spherical_angle (0.01 : ℝ)).differentiable (by norm_num))
    deriv_polyFactor_zero deriv_polyFactor_one

/-- 3D cosine initial magnetization profile
`(cos(cos(π x₀)) sin(0.01), sin(cos(π x₀)) sin(0.01), cos(0.01))`. -/
noncomputable def initMag3DCos (x : EuclideanSpace ℝ (Fin 3)) : MagVec :=
  magVecOf (Real.cos (Real.cos (Real.pi * x 0)) * Real.sin (0.01 : ℝ))
    (Real.sin (Real.cos (Real.pi * x 0)) * Real.sin (0.01 : ℝ)) (Real.cos (0.01 : ℝ))

/-- Unfolds `initMag3DCos`. -/
theorem initMag3DCos_def (x : EuclideanSpace ℝ (Fin 3)) :
    initMag3DCos x = magVecOf (Real.cos (Real.cos (Real.pi * x 0)) * Real.sin (0.01 : ℝ))
      (Real.sin (Real.cos (Real.pi * x 0)) * Real.sin (0.01 : ℝ)) (Real.cos (0.01 : ℝ)) := rfl

/-- Unit-sphere norm of `initMag3DCos`. -/
theorem norm_initMag3DCos (x : EuclideanSpace ℝ (Fin 3)) : ‖initMag3DCos x‖ = 1 :=
  norm_magVecOf_spherical (Real.cos (Real.pi * x 0)) (0.01 : ℝ)

/-- Homogeneous Neumann boundary condition on `[0, 1]³` for `initMag3DCos`. -/
theorem satisfiesHomogeneousNeumannBox_initMag3DCos :
    SatisfiesHomogeneousNeumannBox unitCubeBox3D initMag3DCos := by
  have hθ : ∀ r, HasDerivAt (fun s : ℝ ↦ Real.cos (Real.pi * s))
      (-Real.sin (Real.pi * r) * Real.pi) r := fun r ↦ by
    have hl : HasDerivAt (fun s : ℝ ↦ Real.pi * s) Real.pi r := by
      simpa using (hasDerivAt_id r).const_mul Real.pi
    exact hl.cos
  refine satisfiesHomogeneousNeumannBox_coord0 (fun r ↦ (hθ r).differentiableAt)
    ((contDiff_spherical_angle (0.01 : ℝ)).differentiable (by norm_num)) ?_ ?_
  · rw [(hθ 0).deriv]; simp
  · rw [(hθ 1).deriv]; simp

/-- 3D nested-cosine initial magnetization profile
`(cos(cos(cos(π x₀))) sin(π x₀), sin(cos(cos(π x₀))) sin(π x₀), cos(π x₀))`. -/
noncomputable def initMag3DNestedCos (x : EuclideanSpace ℝ (Fin 3)) : MagVec :=
  magVecOf (Real.cos (Real.cos (Real.cos (Real.pi * x 0))) * Real.sin (Real.pi * x 0))
    (Real.sin (Real.cos (Real.cos (Real.pi * x 0))) * Real.sin (Real.pi * x 0))
    (Real.cos (Real.pi * x 0))

/-- Unfolds `initMag3DNestedCos`. -/
theorem initMag3DNestedCos_def (x : EuclideanSpace ℝ (Fin 3)) :
    initMag3DNestedCos x = magVecOf
      (Real.cos (Real.cos (Real.cos (Real.pi * x 0))) * Real.sin (Real.pi * x 0))
      (Real.sin (Real.cos (Real.cos (Real.pi * x 0))) * Real.sin (Real.pi * x 0))
      (Real.cos (Real.pi * x 0)) := rfl

/-- Unit-sphere norm of `initMag3DNestedCos`. -/
theorem norm_initMag3DNestedCos (x : EuclideanSpace ℝ (Fin 3)) : ‖initMag3DNestedCos x‖ = 1 :=
  norm_magVecOf_spherical (Real.cos (Real.cos (Real.pi * x 0))) (Real.pi * x 0)

/-- `initMag3DNestedCos` does not satisfy homogeneous Neumann boundary conditions on `[0, 1]³`
(at `x₀ = 0`, its `x₀`-normal derivative has nonvanishing first component `π cos(cos(1))`). -/
theorem not_satisfiesHomogeneousNeumannBox_initMag3DNestedCos :
    ¬ SatisfiesHomogeneousNeumannBox unitCubeBox3D initMag3DNestedCos := by
  intro hN
  have hy0 : (0 : Fin 2 → ℝ) ∈ BoxIntegral.Box.Icc (unitCubeBox3D.face 0) :=
    ⟨fun _ ↦ le_rfl, fun _ ↦ zero_le_one⟩
  have hzero : (WithLp.toLp 2 ((0 : Fin 3).insertNth (α := fun _ ↦ ℝ)
      (unitCubeBox3D.lower 0) 0) : EuclideanSpace ℝ (Fin 3)) = 0 := by
    rw [unitCubeBox3D_def]; ext j; fin_cases j <;> simp
  have hfd0 : fderiv ℝ initMag3DNestedCos 0 (EuclideanSpace.single 0 (1 : ℝ)) = 0 := by
    have h00 := (hN 0 0 hy0).2; rwa [hzero] at h00
  let e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 (1 : ℝ)
  have hdiff : DifferentiableAt ℝ initMag3DNestedCos 0 := by
    have h0 : ContDiff ℝ 1 (fun z : EuclideanSpace ℝ (Fin 3) ↦ Real.pi * z 0) :=
      contDiff_const.mul (contDiff_piLp_apply 2 (i := (0 : Fin 3)))
    exact (contDiff_magVecOf (h0.cos.cos.cos.mul h0.sin) (h0.cos.cos.sin.mul h0.sin)
      h0.cos).differentiable one_ne_zero 0
  have hdiff' : DifferentiableAt ℝ initMag3DNestedCos ((0 : ℝ) • e₀) := by simpa using hdiff
  have hφ0 : HasDerivAt (fun t : ℝ ↦ initMag3DNestedCos (t • e₀)) 0 0 := by
    have h1 : HasDerivAt (fun t : ℝ ↦ t • e₀) e₀ 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const e₀
    have h2 : HasDerivAt (fun t : ℝ ↦ initMag3DNestedCos (t • e₀))
        (fderiv ℝ initMag3DNestedCos ((0 : ℝ) • e₀) e₀) 0 := by
      simpa [Function.comp_def] using hdiff'.hasFDerivAt.comp_hasDerivAt 0 h1
    simpa [zero_smul, show e₀ = EuclideanSpace.single 0 (1 : ℝ) from rfl, hfd0] using h2
  have hpi : HasDerivAt (fun t : ℝ ↦ Real.pi * t) Real.pi 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul Real.pi
  have hx : HasDerivAt (fun t : ℝ ↦ Real.cos (Real.cos (Real.cos (Real.pi * t))) *
      Real.sin (Real.pi * t)) (Real.cos (Real.cos 1) * Real.pi) 0 := by
    simpa using (hpi.cos.cos.cos).fun_mul hpi.sin
  have hy : HasDerivAt (fun t : ℝ ↦ Real.sin (Real.cos (Real.cos (Real.pi * t))) *
      Real.sin (Real.pi * t)) (Real.sin (Real.cos 1) * Real.pi) 0 := by
    simpa using (hpi.cos.cos.sin).fun_mul hpi.sin
  have hz : HasDerivAt (fun t : ℝ ↦ Real.cos (Real.pi * t)) 0 0 := by simpa using hpi.cos
  have hraw := hasDerivAt_magVecOf hx hy hz
  have hfn : (fun t : ℝ ↦ magVecOf
      (Real.cos (Real.cos (Real.cos (Real.pi * t))) * Real.sin (Real.pi * t))
      (Real.sin (Real.cos (Real.cos (Real.pi * t))) * Real.sin (Real.pi * t))
      (Real.cos (Real.pi * t))) = fun t : ℝ ↦ initMag3DNestedCos (t • e₀) :=
    funext fun t ↦ by simp [initMag3DNestedCos_def, e₀]
  rw [hfn] at hraw
  have heq := congrArg (fun v : MagVec ↦ v 0) (hφ0.unique hraw)
  simp only [PiLp.zero_apply, magVecOf_apply_zero] at heq
  have hcos_lt : Real.cos 1 < 1 := by
    have h := Real.sin_pos_of_pos_of_lt_pi zero_lt_one (by linarith [Real.two_le_pi])
    nlinarith [Real.cos_sq_add_sin_sq (1 : ℝ)]
  have hcos_pos : 0 < Real.cos (Real.cos 1) := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [Real.cos_one_pos, Real.two_le_pi], by linarith [Real.two_le_pi]⟩
  nlinarith [Real.two_le_pi]

end BenchmarksAndProfiles

end Papers.arxiv_2603_17477
